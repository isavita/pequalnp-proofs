import PaidSuccessors
import PaidRestrictions
import CompactCases

namespace PaidCircuit
open SynthesisBounds TableRestriction

def Excludes (t : Nat) (p : BudgetState) : Prop :=
  ∀ k n, k ≤ p.1 → n ≤ p.2.1 → ¬ Live t p.2.2.toFinset k n

def successors (t : Nat) (p : BudgetState) : List BudgetState :=
  (match p.1 with | 0 => [] | b+1 => nextBin t b p.2.1 p.2.2) ++
  (match p.2.1 with | 0 => [] | n+1 => nextInv t p.1 n p.2.2)

lemma complete {t : Nat} {p : BudgetState} (sorted : p.2.2.Pairwise (· < ·))
    (missing : t ∉ p.2.2) (allNext : ∀ q ∈ successors t p, Excludes t q) : Excludes t p := by
  rcases p with ⟨bins,ns,xs⟩
  intro k n hk hn run
  change k ≤ bins at hk
  change n ≤ ns at hn
  change t ∉ xs at missing
  change xs.Pairwise (· < ·) at sorted
  generalize before : xs.toFinset = S at run
  cases run with
  | done =>
    apply missing
    rw [← List.mem_toFinset,before]
    simp
  | @binary D j i a b d op ab used fa fb prop rest =>
    cases bins with
    | zero => omega
    | succ budget =>
      have cap : j ≤ budget := by omega
      have goal : ∃ s, (budget,ns,s) ∈ nextBin t budget ns xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
        rcases Nat.lt_or_gt_of_ne ab with lt | gt
        · exact bin_member sorted before lt op used fa fb prop rest cap
        · have comm := gate_comm (a := a) (b := b) op
          have rev : xs.toFinset = insert b (insert a (D.erase (gate d b a))) := by
            rw [← comm,Finset.insert_comm b a,before]
          exact bin_member sorted rev gt op (comm ▸ used) (comm ▸ fb) (comm ▸ fa) (comm ▸ prop) rest cap
      obtain ⟨s,hm,he,_⟩ := goal
      exact allNext _ (List.mem_append_left _ hm) _ _ cap hn (he.symm ▸ rest)
  | @invert D j i a used fa prop rest =>
    cases ns with
    | zero => omega
    | succ negs =>
      obtain ⟨s,hm,he,_⟩ := inv_member (negs := negs) sorted before used fa prop rest hk
      exact allNext _ (List.mem_append_right _ hm) _ _ hk (show i ≤ negs by omega) (he.symm ▸ rest)

lemma zeros_list {R : Nat} {xs : List Nat} (distinct : xs.Nodup) :
    zeros R xs.toFinset = zCount xs R := by
  induction xs with
  | nil => simp [zeros,zCount]
  | cons w ws ih =>
    obtain ⟨nw,nd⟩ := List.nodup_cons.mp distinct
    rw [List.toFinset_cons]
    have hsum : zeros R (insert w ws.toFinset) = charge R w + zeros R ws.toFinset :=
      Finset.sum_insert (by simpa using nw : w ∉ ws.toFinset)
    rw [hsum,ih nd]
    cases oh : trivW true R w <;> simp only [zCount,charge,constant,oh,List.filter_cons_of_neg,
      List.filter_cons_of_pos,Bool.false_eq_true,not_false_eq_true,ite_false,ite_true,List.length_cons,
      Nat.zero_add,Nat.add_comm]

lemma excludes_ticket {t : Nat} {p : BudgetState} {v : Ticket}
    (distinct : p.2.2.Nodup) (valid : ValidTicket full64 t v)
    (ok : tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0 = true) : Excludes t p := by
  rcases v with ⟨r,l,price,pool⟩
  rcases valid with ⟨zr,_,proper,floor,setup,setupOK,plen,produces⟩
  obtain ⟨cover,budget⟩ := tally_sound ok
  intro k n hk hn run
  have targetFree : constant r t = false := by
    change (!trivW true r t) = true at proper
    cases z : trivW true r t <;> simp_all [constant]
  obtain ⟨path,short,good⟩ := projection zr targetFree run pool (by
    intro w hw h
    have covered := List.all_eq_true.mp cover w (List.mem_toFinset.mp hw)
    simpa only [h,Bool.false_or,List.contains_iff_mem] using covered)
  have belongs := usePrefix r setup (varsOf true r) path (norm r t) setupOK (produces.symm ▸ good)
  have low := floor (setup ++ path) belongs
  rw [List.length_append,plen] at low
  rw [zeros_list distinct] at short
  change p.1 + price < l + 0 + zCount p.2.2 r at budget
  change l ≤ price + path.length at low
  change path.length + zCount p.2.2 r ≤ k at short
  omega

def relates (s : List Nat) (a b : Nat) : Bool :=
  s.all fun w => !(w.testBit a) || w.testBit b

lemma relates_ok {xs : List Nat} {a b : Nat} (h : relates xs a b = true) : Ordered xs.toFinset a b := by
  intro w hw ha
  have m := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  simpa only [ha,Bool.not_true,Bool.false_or] using m

/-- A base-64 digit encodes one input row of the descent witness. -/
def dropCheck (t : Nat) (p : BudgetState) (code : Nat) : Bool :=
  let a := code % 64
  let b := code/64 % 64
  let c := code/4096 % 64
  let d := code/262144 % 64
  t.testBit a && !t.testBit b && relates p.2.2 a b &&
    (p.2.1 == 0 || (p.2.1 == 1 && t.testBit c && !t.testBit d &&
      relates p.2.2 b c && relates p.2.2 c d))

lemma drop_sound {t code : Nat} {p : BudgetState} (h : dropCheck t p code = true) : Excludes t p := by
  simp only [dropCheck,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨pa,pb⟩,ab⟩,h⟩ := h
  have small (v : Nat) : v%64 < 64 := Nat.mod_lt _ (by decide)
  intro k n hk hn run
  rcases h with z | ⟨⟨⟨⟨one,pc⟩,pd⟩,bc⟩,cd⟩
  · have m := run.mono_rows (small _) (small _) (by omega) (relates_ok ab)
    exact Bool.noConfusion ((m pa).symm.trans pb)
  · rcases run.one_inversion (small _) (small _) (small _) (small _) (by omega)
        (relates_ok ab) (relates_ok bc) (relates_ok cd) with m | m
    · exact Bool.noConfusion ((m pa).symm.trans pb)
    · exact Bool.noConfusion ((m pc).symm.trans pd)

end PaidCircuit
