import FastCoverage
import PEqualNP.Library.OrGateSynthesis

/- SPDX-License-Identifier: Apache-2.0
The fanout mass count follows the cut accounting in open-goat/pequalnp-proofs
PRs 146742 and 157483. The first-occurrence argument uses the twelve raw inputs. -/

/-!
# Recovering twelve singleton tests from the physical producer arms

The physical word of an arm is the union of all rows and columns on which its
singleton input is accepted. A missing cell identifies which rows and columns
are whole. The resulting twelve-bit label is the actual singleton behavior of
the wire, including when several input wires share an OR-path endpoint.
-/

namespace MonotoneMatrix5577210073.StrongSignals
open PEqualNP.Outside.V_meta_124220__k18_search
open Group4.Fanout Target ProducerWire Finset

def fullWord : Nat := 2^36 - 1

private def readSingle (word k : Nat) : Bool :=
  if k < 6 then (List.range 6).all fun j => word.testBit (6*k+j)
  else (List.range 6).all fun i => word.testBit (6*i+(k-6))

def decode (word : Nat) := bits (readSingle word) 12

variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)

def single (w : Fin N) : Nat :=
  bits (fun i => if h : i < 12 then D.value {K.wire ⟨i,h⟩} w else false) 12

theorem single_at (w : Fin N) (i : Fin 12) : (single K w).testBit i.val = D.value {K.wire i} w := by
  simp [single,bits_test,i.isLt]

private theorem single_outside (w : Fin N) {i : Nat} (h : ¬ i < 12) : (single K w).testBit i = false := by
  simp [single,bits_test,h]

private theorem packed_at (f : Fin 6 → Fin 6 → Bool) (r c : Fin 6) :
    (packed f).testBit (6*r.val+c.val) = f r c := by
  let k := 6*r.val+c.val
  have bound : k < 36 := by dsimp [k]; omega
  have rr : (⟨k / 6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext; dsimp [k]; omega
  have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext; dsimp [k]; omega
  change (packed f).testBit k = _
  simp [packed,bits_test,bound,rr,cc]

/-- Every nonfull physical signature determines all twelve raw singleton values. -/
theorem decode_raw (w : Fin N) (proper : raw K w ≠ fullWord) : decode (raw K w) = single K w := by
  have missing : ∃ r c, (D.value {K.row r} w || D.value {K.col c} w) = false := by
    by_contra! all
    apply proper
    rw [raw,← (show packed (fun _ _ => true) = fullWord by decide +kernel)]
    apply congrArg packed
    funext r c
    exact Bool.not_eq_false _ |>.mp (all r c)
  obtain ⟨r0,c0,off⟩ := missing
  have rOff : D.value {K.row r0} w = false := (Bool.or_eq_false_iff.mp off).1
  have cOff : D.value {K.col c0} w = false := (Bool.or_eq_false_iff.mp off).2
  have entry (r c : Fin 6) : (raw K w).testBit (6*r.val+c.val) = (D.value {K.row r} w || D.value {K.col c} w) :=
    packed_at _ r c
  have flag (i : Fin 12) : readSingle (raw K w) i.val = D.value {K.wire i} w := by
    refine Fin.addCases (m := 6) (n := 6) (fun r => ?_) (fun c => ?_) i
    · change readSingle (raw K w) r.val = D.value {K.row r} w
      rw [readSingle,ite_eq_left r.isLt]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true]
      constructor
      · intro h
        simpa [entry,cOff] using h c0.val (List.mem_range.mpr c0.isLt)
      · intro h j hj
        let c : Fin 6 := ⟨j,List.mem_range.mp hj⟩
        simpa [h] using entry r c
    · change readSingle (raw K w) (6+c.val) = D.value {K.col c} w
      simp only [readSingle,show ¬ 6+c.val<6 by omega,↓reduceIte,Nat.add_sub_cancel_left]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true]
      constructor
      · intro h
        simpa [entry,rOff] using h r0.val (List.mem_range.mpr r0.isLt)
      · intro h j hj
        let r : Fin 6 := ⟨j,List.mem_range.mp hj⟩
        simpa [h] using entry r c
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · exact (show (decode (raw K w)).testBit i = readSingle (raw K w) i by simp [decode,bits_test,hi]).trans
      ((flag ⟨i,hi⟩).trans (single_at K w ⟨i,hi⟩).symm)
  · simp [decode,bits_test,hi,single_outside K w hi]

theorem nonzero (w : Fin N) : single K w ≠ 0 ↔ ∃ i : Fin 12, D.value {K.wire i} w = true := by
  constructor
  · contrapose!
    intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < 12
    · simpa using (single_at K w ⟨i,inside⟩).trans (Bool.eq_false_of_not_eq_true (h ⟨i,inside⟩))
    · simpa using single_outside K w inside
  · rintro ⟨i,yes⟩ off
    have h := (single_at K w i).trans yes
    simp [off] at h

private theorem raw_iff (w : Fin N) : raw K w ≠ 0 ↔ single K w ≠ 0 := by
  rw [raw,Target.Producer.packed_nonzero,nonzero]
  constructor
  · rintro ⟨r,c,h⟩
    rcases Bool.or_eq_true_iff.mp h with l | right
    · exact ⟨Fin.castAdd 6 r,l⟩
    · exact ⟨Fin.natAdd 6 c,right⟩
  · rintro ⟨i,h⟩
    revert h
    refine Fin.addCases (m := 6) (n := 6) (fun r hr => ?_) (fun c hc => ?_) i
    · exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl hr)⟩
    · exact ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr hc)⟩

private theorem at_input (inj : Function.Injective K.wire) {w : Fin N} (inp : w ∈ D.input) (nz : single K w ≠ 0) :
    ∃ i : Fin 12, w = K.wire i ∧ single K w = 2^i.val := by
  obtain ⟨i,yes⟩ := (nonzero K w).mp nz
  have eq : w = K.wire i := by simpa [D.inputValue _ _ inp] using yes
  refine ⟨i,eq,?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases small : k < 12
  · let j : Fin 12 := ⟨k,small⟩
    change (single K w).testBit j.val = _
    rw [single_at,D.inputValue _ _ inp,Nat.testBit_two_pow]
    simp [eq,inj.eq_iff,Fin.ext_iff,j]
  · have ne : i.val ≠ k := fun h => small (h ▸ i.isLt)
    simp [single_outside K w small,ne]

noncomputable def pair (w : Fin N) : Nat × Nat := (single K (sides K w).1,single K (sides K w).2)

private theorem par_spec {g : Fin N} (ni : g ∉ D.input) :
    (sides K g).1 ∈ D.parents g ∧ (sides K g).2 ∈ D.parents g ∧
      (sides K g).1 ≠ (sides K g).2 ∧ D.parents g = {(sides K g).1,(sides K g).2} := by
  have pars := sides_parents K ni
  have different : (sides K g).1 ≠ (sides K g).2 := by
    intro e
    have count := D.parentsCard g ni
    simp [pars,e] at count
  exact ⟨pars ▸ Finset.mem_insert_self ..,pars ▸ by simp,different,pars⟩

private theorem single_gate {g : Fin N} (ni : g ∉ D.input) :
    single K g = if D.isOr g then (pair K g).1 ||| (pair K g).2 else (pair K g).1 &&& (pair K g).2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 12
  · let v : Fin 12 := ⟨i,inside⟩
    change (single K g).testBit v.val = _
    rw [single_at,D.gateValue _ _ ni,sides_parents K ni]
    cases op : D.isOr g <;> simp [pair,Nat.testBit_or,Nat.testBit_and,←show v.val = i from rfl,single_at]
  · cases op : D.isOr g <;> simp [pair,Nat.testBit_or,Nat.testBit_and,single_outside K _ inside]

private theorem membership {g : Fin N} (ni : g ∉ D.input) :
    g ∈ producers K ↔ D.isOr g = false ∧ ((pair K g).1 ≠ 0 ∨ (pair K g).2 ≠ 0) := by
  classical
  simp [producers,ni,pair,raw_iff]


noncomputable def strictGates : Finset (Fin N) := by
  classical exact univ.filter fun w => w ∉ D.input ∧ D.isOr w = true ∧
    (pair K w).1 ≠ single K w ∧ (pair K w).2 ≠ single K w

noncomputable def emptyJoins : Finset (Fin N) := by
  classical exact (producers K).filter fun w => Target.Producer.twoLive (pair K w)

noncomputable def livePairOrs : Finset (Fin N) := by
  classical exact univ.filter fun g => g ∉ D.input ∧ D.isOr g = true ∧ (pair K g).1 ≠ 0 ∧ (pair K g).2 ≠ 0

noncomputable def zeroForks : Finset (Fin N) := by
  classical exact (univ.filter (fun g => single K g = 0)).filter (fun g => 2 ≤ D.outdeg g)

theorem strict_subset_livePair : strictGates K ⊆ livePairOrs K := by
  classical
  intro w hw
  obtain ⟨_,gate,op,first,second⟩ := mem_filter.mp hw
  have eq : single K w = (pair K w).1 ||| (pair K w).2 := by simpa [op] using single_gate K gate
  apply mem_filter.mpr
  refine ⟨mem_univ _,gate,op,?_,?_⟩
  · intro zero; exact second (by simpa [zero] using eq.symm)
  · intro zero; exact first (by simpa [zero] using eq.symm)

/-- A positive-positive OR spends one unit even when its raw union equals a
parent. Each zero-signature wire used at least twice consumes another unit. -/
theorem mass_with_forks (inj : Function.Injective K.wire) :
    (livePairOrs K).card + (producers K).card + (emptyJoins K).card + (zeroForks K).card ≤ S.excess + 12 := by
  classical
  let A := univ.filter fun w => single K w = 0
  let I := D.input
  let F (w : Fin N) := (D.parents w ∩ A).card
  have zeroUse (w : Fin N) :
      (if w ∈ livePairOrs K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
      (if w ∈ emptyJoins K then 1 else 0) + F w ≤
      (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0) := by
    by_cases iw : w ∈ I
    · have off : w ∉ producers K := by intro p; exact (mem_filter.mp p).2.1 iw
      simp [F,emptyJoins,livePairOrs,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
    have ni : w ∉ D.input := iw
    obtain ⟨_,_,diff,pars⟩ := par_spec K ni
    let a := (pair K w).1
    let b := (pair K w).2
    have read : F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
      have neq : (sides K w).1 ≠ (sides K w).2 := diff
      change ((D.parents w) ∩ A).card = _
      rw [pars]
      by_cases h : a = 0 <;> by_cases k : b = 0
      all_goals
        simp only [a,b,pair] at h k
        simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
          Finset.singleton_inter_of_notMem,neq,a,b,pair]
    have p := membership K ni
    change w ∈ producers K ↔ D.isOr w = false ∧ (a≠0 ∨ b≠0) at p
    have value := single_gate K ni
    change single K w = if D.isOr w then a ||| b else a &&& b at value
    have st : w ∈ livePairOrs K ↔ D.isOr w = true ∧ a ≠ 0 ∧ b ≠ 0 := by
      simp [livePairOrs,ni,a,b]
    have ej : w ∈ emptyJoins K ↔ w ∈ producers K ∧ a ≠ 0 ∧ b ≠ 0 ∧ a &&& b = 0 := by
      simp [emptyJoins,Target.Producer.twoLive,a,b,and_assoc]
    simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
      A,read,st,ej,p]
    cases op : D.isOr w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
    all_goals simp_all
  have all := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => zeroUse w)
  simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
  have uses : A.card + (zeroForks K).card ≤ (∑ w : Fin N, F w) + 1 := by
    have point (w : Fin N) (_ : w ∈ A) :
        1 + (if 2 ≤ D.outdeg w then 1 else 0) ≤ D.outdeg w + (if w = S.output then 1 else 0) := by
      by_cases last : w = S.output
      · subst w; split_ifs <;> omega
      · have used := S.everyWireUsed w last
        split_ifs <;> omega
    have total := sum_le_sum point
    have count : (∑ w ∈ A, D.outdeg w) = ∑ w : Fin N, F w := sum_uses D.parents A
    have stops : (A.filter fun w => w = S.output).card ≤ 1 := by
      apply (card_le_card (t := {S.output}) ?_).trans_eq (card_singleton _)
      intro w hw
      exact mem_singleton.mpr (mem_filter.mp hw).2
    change A.card + (A.filter fun w => 2 ≤ D.outdeg w).card ≤ _
    simp only [sum_add_distrib,sum_boole,←card_eq_sum_ones,Nat.cast_id] at total
    omega
  have inputs : (I \ A).card ≤ 12 := by
    have sub : I \ A ⊆ (univ : Finset (Fin 12)).image K.wire := by
      intro w hw
      obtain ⟨iw,off⟩ := mem_sdiff.mp hw
      have raw : single K w ≠ 0 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨v,e,_⟩ := at_input K inj iw raw
      exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
    exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ : Finset (Fin 12))) (f:=K.wire)))
  have total := S.excess_count (Nat.zero_lt_of_lt S.output.isLt)
  change S.excess + (N-1) = 2*(N - I.card) at total
  have ia := card_sdiff_add_card_inter I A
  have ai := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at ai
  rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
  have iBound : I.card ≤ N := by simpa using card_le_card (subset_univ I)
  have nonzero := S.output.isLt
  omega

theorem mass_account (inj : Function.Injective K.wire) :
    (strictGates K).card + (producers K).card + (emptyJoins K).card ≤ S.excess + 12 := by
  have inclus := card_le_card (strict_subset_livePair K)
  have bound := mass_with_forks K inj
  omega

#print axioms mass_with_forks

/-- A proper intersection can introduce a new singleton signature. If an AND
output equals an operand, that signature already occurred earlier. -/
def meetSource (p : Nat × Nat) : Option Nat :=
  let w := p.1 &&& p.2
  if w < p.1 ∧ w < p.2 then some w else none

def sources (ps : List (Nat × Nat)) : List Nat :=
  0 :: ((List.range 12).map (fun i => 2^i) ++ ps.filterMap meetSource)

def requests (ps : List (Nat × Nat)) : List Nat :=
  ((ps.flatMap (fun p => [p.1,p.2])).filter fun x => !(sources ps).contains x).dedup

def projectFamily (fam : List (Nat × Nat)) := fam.map (fun p => (decode p.1,decode p.2))

def costCheck (ps : List (Nat × Nat)) : Bool :=
  let budget := 18 - (ps.length + ps.countP Target.Producer.twoLive)
  let need := requests ps
  PEqualNP.OrGateSynthesis.indexedSearch (sources ps) budget (budget - need.length) need

private theorem first_occurrences (inj : Function.Injective K.wire) (ps : List (Nat × Nat))
    (same : ((reverseWires K).map (pair K)).Perm ps) :
    ∃ U : Finset Nat, (requests ps).toFinset ⊆ U ∧ U.card ≤ (strictGates K).card ∧
      ∀ w ∈ U, ∃ a ∈ (sources ps).toFinset ∪ U, ∃ b ∈ (sources ps).toFinset ∪ U,
        a < w ∧ b < w ∧ a ||| b = w := by
  classical
  let seeds := (sources ps).toFinset
  let V := (univ : Finset (Fin N)).image (single K)
  let U := V \ seeds
  have avail (g : Fin N) : single K g ∈ seeds ∪ U := by
    by_cases hs : single K g ∈ seeds
    · exact mem_union_left _ hs
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),hs⟩)
  have generated (w : Nat) (hw : w ∈ U) :
      ∃ g ∈ strictGates K, single K g = w ∧
        ∃ a ∈ seeds ∪ U, ∃ b ∈ seeds ∪ U, a<w ∧ b<w ∧ a ||| b=w := by
    obtain ⟨inV,off⟩ := mem_sdiff.mp hw
    obtain ⟨v,_,value⟩ := mem_image.mp inV
    let occurrences := (univ : Finset (Fin N)).filter (fun g => single K g = w)
    have existsOne : occurrences.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,value⟩⟩
    let g := occurrences.min' existsOne
    have eq : single K g = w := (mem_filter.mp (occurrences.min'_mem existsOne)).2
    have nz : w ≠ 0 := by intro e; exact off (by simp [seeds,sources,e])
    have gate : g ∉ D.input := by
      intro inp
      obtain ⟨i,_,hit⟩ := at_input K inj inp (eq ▸ nz)
      apply off
      apply List.mem_toFinset.mpr
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,hit.symm.trans eq⟩))
    have read := par_spec K gate
    let a := (sides K g).1
    let b := (sides K g).2
    have diff {p} (member : p ∈ D.parents g) : single K p ≠ w := by
      intro hw
      exact (not_lt_of_ge (occurrences.min'_le p (mem_filter.mpr ⟨mem_univ _,hw⟩))) (D.earlier member)
    have va := single_gate K gate
    change single K g = if D.isOr g then single K a ||| single K b else single K a &&& single K b at va
    have op : D.isOr g = true := by
      cases op : D.isOr g
      · have meet : single K a &&& single K b = w := by simpa [op,eq] using va.symm
        have la : w < single K a := lt_of_le_of_ne (meet ▸ Nat.and_le_left) (Ne.symm (diff read.1))
        have lb : w < single K b := lt_of_le_of_ne (meet ▸ Nat.and_le_right) (Ne.symm (diff read.2.1))
        have pr : g ∈ producers K := (membership K gate).mpr ⟨op,Or.inl (show single K a ≠ 0 by omega)⟩
        have rg : g ∈ reverseWires K := by simpa [reverseWires] using pr
        have inside : pair K g ∈ ps := same.mem_iff.mp (List.mem_map_of_mem (f:=pair K) rg)
        have tag : meetSource (pair K g) = some w := by
          change (if single K a &&& single K b < single K a ∧ single K a &&& single K b < single K b then some (single K a &&& single K b) else none) = some w
          rw [meet,ite_eq_left ⟨la,lb⟩]
        exact False.elim (off (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,inside,tag⟩)))))
      · rfl
    have join : single K a ||| single K b = w := by simpa [op,eq] using va.symm
    have strict : g ∈ strictGates K := mem_filter.mpr ⟨mem_univ _,gate,op,
      eq ▸ diff read.1,eq ▸ diff read.2.1⟩
    exact ⟨g,strict,eq,_,avail a,_,avail b,lt_of_le_of_ne (join ▸ Nat.left_le_or) (diff read.1),
      lt_of_le_of_ne (join ▸ Nat.right_le_or) (diff read.2.1),join⟩
  refine ⟨U,?_,?_,?_⟩
  · intro w hw
    obtain ⟨need,off⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
    obtain ⟨p,inside,side⟩ := List.mem_flatMap.mp need
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp (same.mem_iff.mpr inside)
    have h : w ∈ V := by
      rcases List.mem_cons.mp side with rfl | right
      · exact mem_image_of_mem _ (mem_univ _)
      · obtain rfl := List.mem_singleton.mp right
        exact mem_image_of_mem _ (mem_univ _)
    exact mem_sdiff.mpr ⟨h,by simpa [seeds] using off⟩
  · apply (card_le_card (t := (strictGates K).image (single K)) ?_).trans card_image_le
    intro w hw
    obtain ⟨g,hg,eq,_⟩ := generated w hw
    exact mem_image.mpr ⟨g,hg,eq⟩
  · intro w hw
    obtain ⟨_,_,_,rest⟩ := generated w hw
    exact rest

private theorem counts (ps : List (Nat × Nat)) (same : ((reverseWires K).map (pair K)).Perm ps) :
    ps.length = (producers K).card ∧ ps.countP Target.Producer.twoLive = (emptyJoins K).card := by
  classical
  constructor
  · simpa [reverseWires] using same.length_eq.symm
  · let selected := (reverseWires K).filter (fun g => Target.Producer.twoLive (pair K g))
    have nd : selected.Nodup := ((producers K).sort_nodup _).sublist (List.filter_sublist)
    have eq : selected.toFinset = emptyJoins K := by ext g; simp [selected,reverseWires,emptyJoins]
    rw [←eq,List.toFinset_card_of_nodup nd,←same.countP_eq Target.Producer.twoLive,List.countP_map,List.countP_eq_length_filter]
    rfl

private theorem projected_order (fam : List (Nat × Nat))
    (per : (chronological K).Perm fam) (proper : ∀ p ∈ fam, p.1 ≠ fullWord ∧ p.2 ≠ fullWord) :
    ((reverseWires K).map (pair K)).Perm (projectFamily fam) := by
  have perm : ((reverseWires K).map (pairWord K)).Perm fam :=
    (List.reverse_perm _).symm.trans per
  have same : ((reverseWires K).map (pair K)).Perm (projectFamily fam) := by
    have e : (reverseWires K).map (pair K) =
        ((reverseWires K).map (pairWord K)).map (fun p => (decode p.1,decode p.2)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro g hg
      obtain ⟨a,b⟩ := proper (pairWord K g) (perm.mem_iff.mp (List.mem_map_of_mem (f:=pairWord K) hg))
      exact Prod.ext (decode_raw K _ a).symm (decode_raw K _ b).symm
    exact e ▸ perm.map _
  exact same

/-- Every actual family of nonfull physical operands passes the strengthened
shared-OR budget, including both operands of each designated AND gate. -/
theorem necessary_cost (inj : Function.Injective K.wire) (bound : S.excess ≤ 6) (fam : List (Nat × Nat))
    (per : (chronological K).Perm fam) (proper : ∀ p ∈ fam, p.1 ≠ fullWord ∧ p.2 ≠ fullWord) :
    costCheck (projectFamily fam) = true := by
  have same := projected_order K fam per proper
  obtain ⟨U,sub,size,generation⟩ := first_occurrences K inj _ same
  obtain ⟨p,d⟩ := counts K _ same
  have total := mass_account K inj
  unfold costCheck
  rw [PEqualNP.OrGateSynthesis.indexedSearch_eq]
  have nd : (requests (projectFamily fam)).Nodup := List.nodup_dedup _
  apply PEqualNP.OrGateSynthesis.search_of_build nd (by omega)
  exact ⟨U,sub,by omega,generation⟩

/-- Gates with zero singleton behavior apart from the designated producers. -/
noncomputable def silentGates : Finset (Fin N) := by
  classical exact (univ \ D.input).filter fun g => g ∉ producers K ∧ single K g = 0

theorem silent_parents {g : Fin N} (h : g ∈ silentGates K) : (pair K g).1 = 0 ∧ (pair K g).2 = 0 := by
  classical
  obtain ⟨inside,off,zero⟩ := mem_filter.mp h
  have gate := (mem_sdiff.mp inside).2
  cases op : D.isOr g
  · have both : ¬ ((pair K g).1 ≠ 0 ∨ (pair K g).2 ≠ 0) :=
      fun yes => off ((membership K gate).mpr ⟨op,yes⟩)
    simpa using both
  · have joined : (pair K g).1 ||| (pair K g).2 = 0 := by simpa [op,zero] using (single_gate K gate).symm
    have left := Nat.left_le_or (n := (pair K g).1) (m := (pair K g).2)
    have right := Nat.right_le_or (n := (pair K g).1) (m := (pair K g).2)
    omega

theorem remaining_positive_is_or {g : Fin N} (gate : g ∉ D.input) (notProd : g ∉ producers K)
    (active : single K g ≠ 0) : D.isOr g = true := by
  cases op : D.isOr g
  · have both : ¬ ((pair K g).1 ≠ 0 ∨ (pair K g).2 ≠ 0) :=
      fun yes => notProd ((membership K gate).mpr ⟨op,yes⟩)
    have zeros : (pair K g).1 = 0 ∧ (pair K g).2 = 0 := by simpa using both
    exact False.elim (active (by simpa [op,zeros.1,zeros.2] using single_gate K gate))
  · rfl

/-- Every strict singleton OR, designated AND, and remaining zero gate uses a
different circuit gate. The bound counts all AND and OR gates of the circuit. -/
theorem gate_partition_bound :
    (strictGates K).card + (producers K).card + (silentGates K).card ≤ (univ \ D.input).card := by
  classical
  have st {g : Fin N} (h : g ∈ strictGates K) : g ∉ D.input ∧ D.isOr g = true ∧ single K g ≠ 0 := by
    obtain ⟨_,gate,op,ne,_⟩ := mem_filter.mp h
    refine ⟨gate,op,fun zero => ?_⟩
    have joined : (pair K g).1 ||| (pair K g).2 = 0 := by simpa [op,zero] using (single_gate K gate).symm
    have left := Nat.left_le_or (n := (pair K g).1) (m := (pair K g).2)
    exact ne (by omega)
  have pd {g : Fin N} (h : g ∈ producers K) : g ∉ D.input ∧ D.isOr g = false :=
    ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  have first : Disjoint (strictGates K) (producers K) := disjoint_left.mpr fun g h f =>
    Bool.false_ne_true ((pd f).2.symm.trans (st h).2.1)
  have second : Disjoint (strictGates K ∪ producers K) (silentGates K) := by
    apply disjoint_left.mpr
    intro g h z
    obtain ⟨_,off,zero⟩ := mem_filter.mp z
    exact (mem_union.mp h).elim (fun s => (st s).2.2 zero) off
  rw [←card_union_of_disjoint first,←card_union_of_disjoint second]
  apply card_le_card
  intro g h
  rcases mem_union.mp h with live | zero
  · exact mem_sdiff.mpr ⟨mem_univ _,(mem_union.mp live).elim (fun s => (st s).1) (fun p => (pd p).1)⟩
  · exact (mem_filter.mp zero).1

/-- A certified lower bound on raw union synthesis limits the combined
number of all other zero-behavior AND and OR gates. -/
theorem silent_gate_budget (inj : Function.Injective K.wire) (fam : List (Nat × Nat))
    (per : (chronological K).Perm fam) (proper : ∀ p ∈ fam, p.1 ≠ fullWord ∧ p.2 ≠ fullWord) {price : Nat}
    (low : ¬ PEqualNP.OrGateSynthesis.CanBuild (sources (projectFamily fam)) (requests (projectFamily fam)) price) :
    price + 1 + fam.length + (silentGates K).card ≤ (univ \ D.input).card := by
  have same := projected_order K fam per proper
  obtain ⟨U,req,le,parents⟩ := first_occurrences K inj _ same
  have bound : price < (strictGates K).card := by
    by_contra! contrary
    exact low ⟨U,req,le.trans contrary,parents⟩
  have size : fam.length = (producers K).card := by simpa [projectFamily] using (counts K _ same).1
  have total := gate_partition_bound K
  omega

#print axioms silent_parents
#print axioms remaining_positive_is_or
#print axioms gate_partition_bound
#print axioms silent_gate_budget

#print axioms necessary_cost

#print axioms mass_account
#print axioms decode_raw
end MonotoneMatrix5577210073.StrongSignals
