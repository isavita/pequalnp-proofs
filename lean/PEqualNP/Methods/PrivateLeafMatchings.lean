import PEqualNP.Defs

namespace PEqualNP.Methods.PrivateLeafMatchings

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Incidences completely determine whether a finite set of labelled edges is a matching. -/
def IsMatching (inc : V → E → Prop) (m : Finset E) : Prop :=
  ∀ v, ∀ e ∈ m, inc v e → ∀ f ∈ m, inc v f → e = f

abbrev Matching (inc : V → E → Prop) := {m : Finset E // IsMatching inc m}

abbrev Leaf (leaves : V → ℕ) := Σ v, Fin (leaves v)

/-- The newly added vertex indexed by a leaf is incident only to its own private edge. -/
def augmented (inc : V → E → Prop) (leaves : V → ℕ) :
    V ⊕ Leaf leaves → E ⊕ Leaf leaves → Prop
  | .inl v, .inl e => inc v e
  | .inl v, .inr p => p.1 = v
  | .inr p, e => e = .inr p

def free (inc : V → E → Prop) (m : Finset E) (v : V) : Prop := ∀ e ∈ m, ¬ inc v e

abbrev ChoiceAt (inc : V → E → Prop) (leaves : V → ℕ) (m : Finset E) (v : V) :=
  {o : Option (Fin (leaves v)) // o.isSome = true → free inc m v}

private def original {inc : V → E → Prop} {leaves : V → ℕ} (a : Matching (augmented inc leaves)) :
    Matching inc :=
  ⟨a.val.toLeft, fun v e he hv f hf hw => by
    have eq := a.property (.inl v) (.inl e) (Finset.mem_toLeft.mp he) hv
      (.inl f) (Finset.mem_toLeft.mp hf) hw
    exact Sum.inl.inj eq⟩

private noncomputable def chooseLeaf {inc : V → E → Prop} {leaves : V → ℕ}
    (a : Matching (augmented inc leaves)) (v : V) : Option (Fin (leaves v)) := by
  classical
  exact if h : ∃ j : Fin (leaves v), Sum.inr ⟨v,j⟩ ∈ a.val then some h.choose else none

private theorem chosen {inc : V → E → Prop} {leaves : V → ℕ} (a : Matching (augmented inc leaves))
    (v : V) (j : Fin (leaves v)) :
    chooseLeaf a v = some j ↔ Sum.inr ⟨v,j⟩ ∈ a.val := by
  classical
  unfold chooseLeaf
  split
  · next h =>
    constructor
    · intro eq
      cases Option.some.inj eq
      exact h.choose_spec
    · intro hj
      have eq := a.property (.inl v) (.inr ⟨v,h.choose⟩) h.choose_spec rfl (.inr ⟨v,j⟩) hj rfl
      have ij : h.choose = j := by simpa using Sum.inr.inj eq
      rw [ij]
  · next h =>
      constructor
      · intro eq
        cases eq
      · intro hj
        exact False.elim (h ⟨j,hj⟩)

private noncomputable def choice {inc : V → E → Prop} {leaves : V → ℕ}
    (a : Matching (augmented inc leaves)) (v : V) : ChoiceAt inc leaves (original a).val v := by
  classical
  refine ⟨chooseLeaf a v,?_⟩
  intro selected e he incident
  cases h : chooseLeaf a v with
  | none => simp [h] at selected
  | some j =>
    have hj := (chosen a v j).mp h
    have eq := a.property (.inl v) (.inl e) (Finset.mem_toLeft.mp he) incident
      (.inr ⟨v,j⟩) hj rfl
    cases eq

private noncomputable def attach {inc : V → E → Prop} {leaves : V → ℕ}
    (m : Matching inc) (o : ∀ v, ChoiceAt inc leaves m.val v) : Matching (augmented inc leaves) := by
  classical
  let use := Finset.univ.filter (fun p : Leaf leaves => (o p.1).val = some p.2)
  refine ⟨m.val.disjSum use,?_⟩
  intro v e he hve f hf hvf
  cases v with
  | inr p => exact hve.trans hvf.symm
  | inl v =>
    cases e with
    | inl e =>
      have old := Finset.inl_mem_disjSum.mp he
      cases f with
      | inl f => exact congrArg Sum.inl (m.property v e old hve f (Finset.inl_mem_disjSum.mp hf) hvf)
      | inr p =>
        rcases p with ⟨u,j⟩
        change u=v at hvf
        subst v
        have used : (o u).val = some j := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hf)).2
        exact False.elim ((o u).property (by simp [used]) e old hve)
    | inr p =>
      rcases p with ⟨u,j⟩
      change u=v at hve
      subst v
      have used : (o u).val = some j := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp he)).2
      cases f with
      | inl f => exact False.elim ((o u).property (by simp [used]) f (Finset.inl_mem_disjSum.mp hf) hvf)
      | inr p =>
        rcases p with ⟨v,k⟩
        change v=u at hvf
        subst v
        have also : (o u).val = some k := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hf)).2
        cases Option.some.inj (used.symm.trans also)
        rfl

private theorem attach_old {inc : V → E → Prop} {leaves : V → ℕ}
    (m : Matching inc) (o : ∀ v, ChoiceAt inc leaves m.val v) :
    original (attach m o) = m := by
  apply Subtype.ext
  exact Finset.toLeft_disjSum

private theorem attach_chosen {inc : V → E → Prop} {leaves : V → ℕ}
    (m : Matching inc) (o : ∀ v, ChoiceAt inc leaves m.val v) (v : V) :
    chooseLeaf (attach m o) v = (o v).val := by
  classical
  cases h : (o v).val with
  | some j =>
    apply (chosen _ _ _).mpr
    simp [attach,h]
  | none =>
    cases hg : chooseLeaf (attach m o) v with
    | none => rfl
    | some j =>
      have hj := (chosen _ _ _).mp hg
      simp [attach,h] at hj

/-- Restricting an augmented matching to its old edges leaves an independent
choice of a private edge, or no edge, at each uncovered old vertex. -/
noncomputable def extensionEquiv (inc : V → E → Prop) (leaves : V → ℕ) :
    Matching (augmented inc leaves) ≃ Σ m : Matching inc, ∀ v, ChoiceAt inc leaves m.val v where
  toFun a := ⟨original a,choice a⟩
  invFun a := attach a.1 a.2
  left_inv a := by
    classical
    apply Subtype.ext
    ext e
    cases e with
    | inl e => simp [attach,original]
    | inr p => rcases p with ⟨v,j⟩; simp [attach,choice,chosen]
  right_inv a := by
    rcases a with ⟨m,o⟩
    apply Sigma.ext (attach_old m o)
    apply Function.hfunext (by rfl)
    intro v v' hv
    cases eq_of_heq hv
    apply (Subtype.heq_iff_coe_eq (fun x => ?_)).mpr
    · exact attach_chosen m o v
    · change (x.isSome = true → free inc (original (attach m o)).val v) ↔ _
      rw [attach_old m o]

noncomputable instance (inc : V → E → Prop) : Fintype (Matching inc) := Fintype.ofFinite _
noncomputable instance (inc : V → E → Prop) (leaves : V → ℕ) (m : Finset E) (v : V) :
    Fintype (ChoiceAt inc leaves m v) := Fintype.ofFinite _

open scoped Classical

private theorem numberOfChoices (inc : V → E → Prop) (leaves : V → ℕ) (m : Finset E) (v : V) :
    Fintype.card (ChoiceAt inc leaves m v) = if free inc m v then leaves v+1 else 1 := by
  classical
  by_cases h : free inc m v
  · let e : ChoiceAt inc leaves m v ≃ Option (Fin (leaves v)) :=
      ⟨Subtype.val,fun x => ⟨x,fun _ => h⟩,fun _ => rfl,fun _ => rfl⟩
    rw [ite_eq_left h,Fintype.card_congr e]
    simp
  · let e : ChoiceAt inc leaves m v ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨none,by simp⟩
        left_inv := by
          intro x
          apply Subtype.ext
          cases eq : x.val with
          | none => rfl
          | some j => exact False.elim (h (x.property (by simp [eq])))
        right_inv := fun _ => rfl }
    rw [ite_eq_right h,Fintype.card_congr e]
    simp

def liftedWeight (w : E → ℕ) {leaves : V → ℕ} : E ⊕ Leaf leaves → ℕ
  | .inl e => w e
  | .inr _ => 1

/-- For arbitrary nonnegative integer edge activities and arbitrary private leaf counts,
summing the augmented matching weights multiplies each old matching by
one plus the leaf count at each uncovered vertex. -/
theorem partition_with_private_leaves (inc : V → E → Prop) (leaves : V → ℕ) (w : E → ℕ) :
    (∑ a : Matching (augmented inc leaves), ∏ e ∈ a.val, liftedWeight w e) =
      ∑ m : Matching inc, (∏ e ∈ m.val, w e) * ∏ v, if free inc m.val v then leaves v+1 else 1 := by
  classical
  calc
    _ = ∑ q : (Σ m : Matching inc, ∀ v, ChoiceAt inc leaves m.val v), (∏ e ∈ q.1.val, w e) := by
      apply Fintype.sum_equiv (extensionEquiv inc leaves)
      intro a
      change (∏ e ∈ a.val, liftedWeight w e) = ∏ e ∈ a.val.toLeft, w e
      rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
      simp [liftedWeight]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro m _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,numberOfChoices]
      exact Nat.mul_comm _ _

/-- Every positive vertex activity is realized by attaching one fewer private leaves.
The original edge activities are retained and the new edge weights are one. -/
theorem realize_vertex_activities (inc : V → E → Prop) (activities : V → ℕ)
    (positive : ∀ v, 0 < activities v) (w : E → ℕ) :
    (∑ a : Matching (augmented inc (fun v => activities v - 1)), ∏ e ∈ a.val, liftedWeight w e) =
      ∑ m : Matching inc, (∏ e ∈ m.val, w e) * ∏ v, if free inc m.val v then activities v else 1 := by
  have restore (v : V) : activities v - 1 + 1 = activities v := Nat.sub_add_cancel (positive v)
  simpa only [restore] using partition_with_private_leaves inc (fun v => activities v - 1) w

end PEqualNP.Methods.PrivateLeafMatchings
