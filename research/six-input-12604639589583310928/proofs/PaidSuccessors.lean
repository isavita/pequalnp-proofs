import PaidObstructions
import PackedPairs

namespace PaidCircuit
open SynthesisBounds TableRestriction

lemma rows_covered {t : Nat} {state : List Nat} {k n : Nat} (hp : Live t state.toFinset k n) :
    opposing full64 t &&& coveredPairs state = opposing full64 t := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases row : (opposing full64 t).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    simp only [opposing,Nat.testBit_and,leftAt,rightAt,Bool.and_eq_true] at row
    by_cases hi : i/64 < 65
    · by_cases hj : i/65 < 64
      · simp only [hi,hj,ite_true,Nat.testBit_and,Nat.testBit_xor,Bool.and_eq_true] at row
        have hq : full64.testBit (i%65) = true ∧ t.testBit (i%65) = false := by
          cases a : full64.testBit (i%65) <;> cases b : t.testBit (i%65) <;> simp_all
        have psmall : i%64 < 64 := Nat.mod_lt _ (by decide)
        have qsmall : i%65 < 64 := by
          by_contra! tooBig
          have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : full64 < 2^64)
            (Nat.pow_le_pow_right (by decide) tooBig))
          exact Bool.noConfusion (hq.1.symm.trans z)
        by_contra hn
        have same (w : Nat) (hw : w ∈ state) : w.testBit (i%64) = w.testBit (i%65) := by
          by_contra ne
          apply hn
          apply memberPairs hw
          simp only [distinctPairs,Nat.testBit_xor,leftAt,rightAt,hi,hj,ite_true]
          cases x : w.testBit (i%64) <;> cases y : w.testBit (i%65) <;> simp_all
        have go := hp.equal_rows psmall qsmall
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)) ▸ hv)
          (fun w hw hv => (same w (List.mem_toFinset.mp hw)).symm ▸ hv)
        exact Bool.noConfusion ((go.1 row.1.2).symm.trans hq.2)
      · simp [hj] at row
    · simp [hi] at row

lemma gate_comm {d a b : Nat} (hd : d < 2) : gate d a b = gate d b a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · change wire (a &&& b) = wire (b &&& a)
    rw [Nat.and_comm a b]
  · change wire (a ||| b) = wire (b ||| a)
    rw [Nat.or_comm a b]

lemma next_set {xs : List Nat} {D : Finset Nat} {a b c : Nat}
    (before : xs.toFinset = insert a (insert b (D.erase c))) (used : c ∈ D) :
    (applyStep xs a b c (decide (a ∈ D)) (decide (b ∈ D))).toFinset = D := by
  ext w
  have index : w ∈ xs ↔ w = a ∨ w = b ∨ (w ≠ c ∧ w ∈ D) := by
    rw [← List.mem_toFinset,before]
    simp
  simp only [List.mem_toFinset,mem_applyStep,decide_eq_true_eq,index]
  by_cases ha : w = a <;> by_cases hb : w = b <;> by_cases hc : w = c <;> simp_all

abbrev BudgetState := Nat × Nat × List Nat

def within (t bins : Nat) (xs : List Nat) : Bool :=
  decide (xs.length ≤ bins+1) && (opposing full64 t &&& coveredPairs xs == opposing full64 t)

lemma within_live {t bins n k : Nat} {xs : List Nat} (nodup : xs.Nodup) (live : Live t xs.toFinset k n)
    (budget : k ≤ bins) : within t bins xs = true := by
  have card := live.card_bound
  rw [List.toFinset_card_of_nodup nodup] at card
  simp only [within,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨by omega,rows_covered live⟩

def nextBin (t bins negs : Nat) (xs : List Nat) : List BudgetState :=
  xs.flatMap fun a => xs.flatMap fun b =>
    if a < b then (List.range 2).flatMap fun d =>
      let c := gate d a b
      if !trivW false full64 c && !xs.contains c then
        kpList.filterMap fun keep =>
          let s := applyStep xs a b c keep.1 keep.2
          if within t bins s then some (bins,negs,s) else none
      else []
    else []

def nextInv (t bins negs : Nat) (xs : List Nat) : List BudgetState :=
  xs.flatMap fun a =>
    let c := inv a
    if !trivW false full64 c && !xs.contains c then
      [false,true].filterMap fun keep =>
        let s := applyStep xs a a c keep keep
        if within t bins s then some (bins,negs,s) else none
    else []

lemma bin_member {t bins negs a b d : Nat} {D : Finset Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· < ·)) (before : xs.toFinset = insert a (insert b (D.erase (gate d a b))))
    (lt : a < b) (op : d<2) (used : gate d a b ∈ D) (fa : gate d a b ≠ a) (fb : gate d a b ≠ b)
    (prop : trivW false full64 (gate d a b) = false)
    {k n : Nat} (live : Live t D k n) (budget : k≤bins) :
    ∃ s, (bins,negs,s) ∈ nextBin t bins negs xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
  have ha : a ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have hb : b ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have fresh : gate d a b ∉ xs := by rw [← List.mem_toFinset,before]; simp [fa,fb]
  let ka := decide (a ∈ D)
  let kb := decide (b ∈ D)
  let s := applyStep xs a b (gate d a b) ka kb
  have hs : s.toFinset = D := next_set before used
  have sorted : s.Pairwise (· < ·) := pairwise_applyStep ordered
  have keep : (ka,kb) ∈ kpList := by cases ka <;> cases kb <;> decide
  have yes := within_live (nodup_of_pairwise sorted) (hs.symm ▸ live) budget
  refine ⟨s,?_,hs,sorted⟩
  simp only [nextBin,List.mem_flatMap]
  refine ⟨a,ha,b,hb,?_⟩
  simp only [lt,ite_true,List.mem_flatMap]
  refine ⟨d,List.mem_range.mpr op,?_⟩
  simp only [prop,show xs.contains (gate d a b) = false by simpa using fresh,
    Bool.not_false,Bool.and_self,ite_true,List.mem_filterMap]
  exact ⟨(ka,kb),keep,by simp only [s,yes,ite_true]⟩

lemma inv_member {t bins negs a : Nat} {D : Finset Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· < ·)) (before : xs.toFinset = insert a (D.erase (inv a)))
    (used : inv a ∈ D) (fa : inv a ≠ a) (prop : trivW false full64 (inv a) = false)
    {k n : Nat} (live : Live t D k n) (budget : k≤bins) :
    ∃ s, (bins,negs,s) ∈ nextInv t bins negs xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
  have ha : a ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have fresh : inv a ∉ xs := by rw [← List.mem_toFinset,before]; simp [fa]
  let keep := decide (a ∈ D)
  let s := applyStep xs a a (inv a) keep keep
  have b : xs.toFinset = insert a (insert a (D.erase (inv a))) := by simpa only [Finset.insert_idem] using before
  have hs : s.toFinset = D := next_set b used
  have sorted : s.Pairwise (· < ·) := pairwise_applyStep ordered
  have yes := within_live (nodup_of_pairwise sorted) (hs.symm ▸ live) budget
  have mode : keep ∈ [false,true] := by cases keep <;> decide
  refine ⟨s,List.mem_flatMap.mpr ⟨a,ha,?_⟩,hs,sorted⟩
  simp only [prop,show xs.contains (inv a) = false by simpa using fresh,Bool.not_false,Bool.and_self,ite_true,
    List.mem_filterMap]
  exact ⟨keep,mode,by simp only [s,yes,ite_true]⟩

end PaidCircuit
