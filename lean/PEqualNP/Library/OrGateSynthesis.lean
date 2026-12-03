import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Bits

/-!
# Simultaneous synthesis of unions

Input signals and requested signals are bit masks. One binary OR gate appends
the union of two available masks. A wire can feed arbitrarily many gates. To
supply a missing operand for an unresolved request, the checker searches for
a union of two available masks contained in that request.
-/

namespace PEqualNP.OrGateSynthesis
open Finset

/-- A strictly smaller pair of existing masks already generates this mask. -/
def ready (pool : List Nat) (w : Nat) : Bool :=
  pool.any fun a => a < w && pool.any fun b => b < w && (a ||| b) == w

private theorem ready_iff (pool : List Nat) (w : Nat) :
    ready pool w = true ↔ ∃ a ∈ pool, ∃ b ∈ pool, a < w ∧ b < w ∧ a ||| b = w := by
  simp only [ready, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  aesop

/-- The noninput signals used by a straight-line OR circuit. Strictly smaller
parents allow these signals to be evaluated in increasing numerical order. -/
def CanBuild (seeds required : List Nat) (budget : Nat) : Prop :=
  ∃ used : Finset Nat, required.toFinset ⊆ used ∧ used.card ≤ budget ∧
    ∀ w ∈ used, ∃ a ∈ seeds.toFinset ∪ used, ∃ b ∈ seeds.toFinset ∪ used,
      a < w ∧ b < w ∧ a ||| b = w

private def below (x w : Nat) : Bool := (x ||| w) == w

private theorem parent_below {a b w : Nat} (h : below (a ||| b) w = true) :
    below a w = true ∧ below b w = true := by
  have hab : (a ||| b) ||| w = w := beq_iff_eq.mp h
  constructor
  · apply beq_iff_eq.mpr
    calc
      a ||| w = a ||| ((a ||| b) ||| w) := congrArg (a ||| ·) hab.symm
      _ = w := by rwa [←Nat.or_assoc, ←Nat.or_assoc, Nat.or_self]
  · apply beq_iff_eq.mpr
    calc
      b ||| w = b ||| ((a ||| b) ||| w) := congrArg (b ||| ·) hab.symm
      _ = w := by rwa [Nat.or_comm a b, ←Nat.or_assoc, ←Nat.or_assoc, Nat.or_self, Nat.or_comm b a]

private def extensions (pool : List Nat) (w : Nat) : List Nat :=
  let ps := pool.filter fun a => a < w && below a w
  (ps.flatMap fun a => ps.filterMap fun b =>
    let c := a ||| b
    if a < b && c < w && !pool.contains c then some c else none).dedup

private theorem extension_mem {pool : List Nat} {a b c w : Nat}
    (ha : a ∈ pool) (hb : b ∈ pool) (sa : a < c) (sb : b < c)
    (hc : c < w) (join : a ||| b = c) (contained : below c w = true) (fresh : c ∉ pool) :
    c ∈ extensions pool w := by
  have sub := parent_below (join.symm ▸ contained)
  let ps := pool.filter fun v => v < w && below v w
  have pa : a ∈ ps := List.mem_filter.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sa.trans hc), sub.1⟩⟩
  have pb : b ∈ ps := List.mem_filter.mpr ⟨hb, Bool.and_eq_true_iff.mpr ⟨decide_eq_true (sb.trans hc), sub.2⟩⟩
  have diff : a ≠ b := by rintro rfl; rw [Nat.or_self] at join; omega
  apply List.mem_dedup.mpr
  rcases lt_or_gt_of_ne diff with lt | lt
  · apply List.mem_flatMap.mpr
    exact ⟨a,pa,List.mem_filterMap.mpr ⟨b,pb,by simp [join,lt,hc,fresh]⟩⟩
  · apply List.mem_flatMap.mpr
    exact ⟨b,pb,List.mem_filterMap.mpr ⟨a,pa,by simp [Nat.or_comm b a, join,lt,hc,fresh]⟩⟩

private theorem has_extension {seeds known : List Nat} {used : Finset Nat} {w : Nat}
    (joins : ∀ v ∈ used, ∃ a ∈ seeds.toFinset ∪ used, ∃ b ∈ seeds.toFinset ∪ used,
      a < v ∧ b < v ∧ a ||| b = v)
    (hw : w ∈ used) (pending : ready (seeds ++ known) w = false) :
    ∃ c ∈ extensions (seeds ++ known) w, c ∈ used ∧ c ∉ seeds ++ known := by
  let pool := seeds ++ known
  let missing := used.filter fun c => c ∉ pool ∧ below c w = true
  have inside {c} (hc : c ∈ seeds.toFinset ∪ used) (out : c ∉ pool) : c ∈ used := by
    rcases Finset.mem_union.mp hc with h | h
    · exact False.elim (out (List.mem_append_left _ (List.mem_toFinset.mp h)))
    · exact h
  obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := joins w hw
  have proper : below (a ||| b) w = true := by simp [below, ab]
  obtain ⟨subA,subB⟩ := parent_below proper
  have nonempty : ∃ t ∈ missing, t < w := by
    by_cases aIn : a ∈ pool
    · by_cases bIn : b ∈ pool
      · exact False.elim (Bool.false_ne_true (pending.symm.trans ((ready_iff pool w).mpr ⟨a,aIn,b,bIn,sa,sb,ab⟩)))
      · exact ⟨b,Finset.mem_filter.mpr ⟨inside hb bIn,bIn,subB⟩,sb⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨inside ha aIn,aIn,subA⟩,sa⟩
  obtain ⟨witness, member, less⟩ := nonempty
  let c := missing.min' ⟨witness,member⟩
  have cm : c ∈ missing := Finset.min'_mem _ _
  have least {t} (ht : t ∈ missing) : c ≤ t := Finset.min'_le _ _ ht
  have cw := (least member).trans_lt less
  obtain ⟨inUsed,fresh,contained⟩ := Finset.mem_filter.mp cm
  obtain ⟨l,hl,r,hr,sl,sr,eq⟩ := joins c inUsed
  have subs := parent_below (eq.symm ▸ contained)
  have avail {v : Nat} (hv : v ∈ seeds.toFinset ∪ used) (sv : v < c) (sub : below v w = true) :
      v ∈ pool := by
    by_contra out
    have mem : v ∈ missing := Finset.mem_filter.mpr ⟨inside hv out, out, sub⟩
    exact (Nat.not_le_of_gt sv) (least mem)
  have pl := avail hl sl subs.1
  have pr := avail hr sr subs.2
  exact ⟨c,extension_mem pl pr sl sr cw eq contained fresh,inUsed,fresh⟩

/-- With a fixed budget, test whether all still-required signals can be built.
A successful leaf has a strictly smaller pair of parents for every signal. -/
def search (seeds : List Nat) (budget : Nat) : Nat → List Nat → Bool
  | 0, known => decide (known.length ≤ budget) && known.all (ready (seeds ++ known))
  | fuel + 1, known =>
    if budget < known.length then false else
    match known.find? (fun w => !ready (seeds ++ known) w) with
    | none => true
    | some w => known.length < budget &&
        (extensions (seeds ++ known) w).any fun c => search seeds budget fuel (c :: known)

private theorem all_ready {seeds known : List Nat}
    (h : known.find? (fun w => !ready (seeds ++ known) w) = none) :
    known.all (ready (seeds ++ known)) = true := by
  apply List.all_eq_true.mpr
  intro w hw
  have h' := List.find?_eq_none.mp h w hw
  simpa using h'

theorem search_of_build {seeds known : List Nat} {budget fuel : Nat} (nd : known.Nodup)
    (room : budget ≤ known.length + fuel) (build : CanBuild seeds known budget) :
    search seeds budget fuel known = true := by
  induction fuel generalizing known with
  | zero =>
    obtain ⟨used,sub,size,joins⟩ := build
    have le := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at le
    have same : known.toFinset = used := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd]; omega)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (by omega), List.all_eq_true.mpr ?_⟩
    intro w hw
    obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := joins w (sub (List.mem_toFinset.mpr hw))
    rw [←same] at ha hb
    exact (ready_iff _ _).mpr ⟨a,by simpa using ha,b,by simpa using hb,sa,sb,ab⟩
  | succ fuel ih =>
    obtain ⟨used,sub,size,joins⟩ := build
    have len := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd] at len
    simp only [search, show ¬ budget < known.length by omega, ↓reduceIte]
    split
    · rfl
    · rename_i w found
      have hw := List.mem_of_find?_eq_some found
      have pending : ready (seeds ++ known) w = false := by simpa using List.find?_some found
      obtain ⟨c,mem,avail,fresh⟩ := has_extension joins (sub (List.mem_toFinset.mpr hw)) pending
      have off : c ∉ known := fun yes => fresh (List.mem_append_right _ yes)
      have next := List.nodup_cons.mpr ⟨off,nd⟩
      have subset : (c :: known).toFinset ⊆ used := by simpa using Finset.insert_subset_iff.mpr ⟨avail,sub⟩
      have small := Finset.card_le_card subset
      rw [List.toFinset_card_of_nodup next, List.length_cons] at small
      apply Bool.and_eq_true_iff.mpr
      refine ⟨decide_eq_true (by omega), List.any_eq_true.mpr ⟨c,mem,?_⟩⟩
      exact ih next (by simp; omega) ⟨used,subset,size,joins⟩

private theorem complete_at_leaf {seeds known : List Nat} {budget : Nat}
    (bound : known.length ≤ budget) (all : known.all (ready (seeds ++ known)) = true) :
    CanBuild seeds known budget := by
  refine ⟨known.toFinset,Finset.Subset.rfl, (List.toFinset_card_le _).trans bound, ?_⟩
  intro w hw
  obtain ⟨a,ha,b,hb,sa,sb,ab⟩ := (ready_iff _ _).mp (List.all_eq_true.mp all w (List.mem_toFinset.mp hw))
  exact ⟨a,by simpa using ha,b,by simpa using hb,sa,sb,ab⟩

private theorem build_of_search {seeds known : List Nat} {budget fuel : Nat}
    (checked : search seeds budget fuel known = true) : CanBuild seeds known budget := by
  induction fuel generalizing known with
  | zero =>
    obtain ⟨small,ready⟩ := Bool.and_eq_true_iff.mp checked
    exact complete_at_leaf (of_decide_eq_true small) ready
  | succ fuel ih =>
    simp only [search] at checked
    split at checked
    · contradiction
    · rename_i le
      split at checked
      · rename_i none
        exact complete_at_leaf (Nat.le_of_not_lt le) (all_ready none)
      · obtain ⟨_,step⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨c,_,yes⟩ := List.any_eq_true.mp step
        obtain ⟨used,sub,size,joins⟩ := ih yes
        refine ⟨used,?_,size,joins⟩
        intro v hv
        exact sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))

/-- Decide the existence of a shared binary OR circuit using at most `budget`
noninput signals. Inputs and repeated requests are free. -/
theorem check_iff (seeds requested : List Nat) (budget : Nat) :
    let needed := (requested.filter fun w => !seeds.contains w).dedup
    search seeds budget (budget - needed.length) needed = true ↔ CanBuild seeds needed budget := by
  intro needed
  exact ⟨build_of_search, search_of_build (List.nodup_dedup _) (by omega)⟩

#print axioms check_iff
end PEqualNP.OrGateSynthesis
