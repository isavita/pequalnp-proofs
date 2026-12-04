import RectangleCoverPrices
import Mathlib.Data.List.Forall2

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleColoring

abbrev Classes := List (List Nat)

/-- All ways to put v into one existing compatible color class. -/
def reuse (compatible : Nat → Nat → Bool) (v : Nat) : Classes → List Classes
  | [] => []
  | group :: rest =>
    let later := (reuse compatible v rest).map (group :: ·)
    if group.all (compatible v) then ((v :: group) :: rest) :: later else later

/-- Only one fresh color is tried. Earlier color classes retain their order. -/
def colorable (compatible : Nat → Nat → Bool) (k : Nat) : List Nat → Classes → Bool
  | [], _ => true
  | v :: rest, groups =>
    let previous := (reuse compatible v groups).any (colorable compatible k rest)
    previous || (decide (groups.length < k) && colorable compatible k rest ([v] :: groups))

private def Coherent (good : Nat → Prop) (color : Nat → Nat) (group : List Nat) (label : Nat) : Prop :=
  ∀ v ∈ group, good v ∧ color v = label

private theorem reuse_sound {compatible good color v groups labels}
    (allowed : ∀ p q, good p → good q → color p = color q → compatible p q = true)
    (positive : good v) (coherent : List.Forall₂ (Coherent good color) groups labels)
    (present : color v ∈ labels) :
    ∃ next ∈ reuse compatible v groups, List.Forall₂ (Coherent good color) next labels := by
  induction coherent with
  | nil => simp at present
  | @cons group label groups labels hg _ ih =>
    by_cases same : color v = label
    · have accept : group.all (compatible v) = true := by
        apply List.all_eq_true.mpr
        intro w hw
        obtain ⟨yes,eq⟩ := hg w hw
        exact allowed v w positive yes (same.trans eq.symm)
      refine ⟨(v::group)::groups,by simp [reuse,accept],List.Forall₂.cons ?_ ‹_›⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | old
      · exact ⟨positive,same⟩
      · exact hg w old
    · obtain ⟨next,mem,h⟩ := ih ((List.mem_cons.mp present).resolve_left same)
      refine ⟨group::next,?_,List.Forall₂.cons hg h⟩
      simp only [reuse]
      split <;> simp [mem]

private theorem find_coloring {compatible good color k}
    (bound : ∀ v, good v → color v < k)
    (allowed : ∀ p q, good p → good q → color p = color q → compatible p q = true) :
    ∀ {vs groups labels}, (∀ v ∈ vs, good v) →
      List.Forall₂ (Coherent good color) groups labels → labels.Nodup →
      (∀ x ∈ labels, x < k) → colorable compatible k vs groups = true := by
  intro vs
  induction vs with
  | nil => intros; rfl
  | cons v vs ih =>
    intro groups labels goodList agree distinct bounded
    have hv := goodList v (by simp)
    have tail (w) (hw : w ∈ vs) := goodList w (List.mem_cons_of_mem v hw)
    simp only [colorable,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases used : color v ∈ labels
    · obtain ⟨next,member,ok⟩ := reuse_sound allowed hv agree used
      exact Or.inl (List.any_eq_true.mpr ⟨next,member,ih tail ok distinct bounded⟩)
    · have nd : (color v::labels).Nodup := List.nodup_cons.mpr ⟨used,distinct⟩
      have le (x) (hx : x ∈ color v::labels) : x < k := by
        rcases List.mem_cons.mp hx with rfl | old
        · exact bound v hv
        · exact bounded x old
      have sub : (color v::labels).toFinset ⊆ Finset.range k :=
        fun _ hx => Finset.mem_range.mpr (le _ (List.mem_toFinset.mp hx))
      have sz := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup nd,Finset.card_range,List.length_cons,← agree.length_eq] at sz
      refine Or.inr ⟨by omega,ih tail (List.Forall₂.cons ?_ agree) nd le⟩
      intro w h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hv,rfl⟩

def compatibleAt {I J : Type*} (A : I → J → Bool) (cell : Nat → I × J) (p q : Nat) :=
  A (cell p).1 (cell q).2 && A (cell q).1 (cell p).2

/-- Every rectangle labels a compatible color class. An unsuccessful color
search on any list of positive entries excludes a cover of that size. -/
theorem cover_colorable {I J : Type*} {A : I → J → Bool} {r k : Nat}
    (cover : HasRectangleCover A r) (budget : r ≤ k) (cell : Nat → I × J) (vs : List Nat)
    (positive : ∀ v ∈ vs, A (cell v).1 (cell v).2 = true) :
    colorable (compatibleAt A cell) k vs [] = true := by
  classical
  obtain ⟨row,col,exactCover⟩ := cover
  let good (v : Nat) := A (cell v).1 (cell v).2 = true
  have nonempty (v) (h : good v) := (exactCover _ _).mp h
  let chosen (v : Nat) (h : good v) : Fin r := (nonempty v h).choose
  let color (v : Nat) := if h : good v then (chosen v h).val else 0
  have chooseEq (v) (h : good v) : color v = (chosen v h).val := dite_eq_left h
  apply find_coloring (color := color) (good := good) _ _ positive (List.Forall₂.nil : List.Forall₂ _ [] [])
    (by simp) (by simp)
  · intro v hv
    exact (chooseEq v hv) ▸ (chosen v hv).isLt.trans_le budget
  · intro p q hp hq same
    have eq : chosen p hp = chosen q hq := Fin.ext ((chooseEq p hp).symm.trans (same.trans (chooseEq q hq)))
    have ep := (nonempty p hp).choose_spec
    have eq' := (nonempty q hq).choose_spec
    change row (cell p).1 (chosen p hp) = true ∧ col (cell p).2 (chosen p hp) = true at ep
    change row (cell q).1 (chosen q hq) = true ∧ col (cell q).2 (chosen q hq) = true at eq'
    exact Bool.and_eq_true_iff.mpr
      ⟨(exactCover _ _).mpr ⟨chosen p hp,ep.1,by rw [eq]; exact eq'.2⟩,
       (exactCover _ _).mpr ⟨chosen q hq,eq'.1,by rw [←eq]; exact ep.2⟩⟩

#print axioms cover_colorable
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.RectangleColoring
