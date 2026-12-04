import RectangleColoring
import RectanglePartitionPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.PartitionColoring
open RectangleColoring

private def sharedLabel {I : Type*} [DecidableEq I] (label : Nat → I) (g h : List Nat) : Bool :=
  g.any fun p => h.any fun q => decide (label p = label q)

def separate {I J : Type*} [DecidableEq I] [DecidableEq J] (cell : Nat → I × J) : Classes → Bool
  | [] => true
  | group :: rest =>
    rest.all (fun h => !(sharedLabel (fun p => (cell p).1) group h &&
                         sharedLabel (fun p => (cell p).2) group h)) && separate cell rest

def possible {I J : Type*} [DecidableEq I] [DecidableEq J] (cell : Nat → I × J)
    (compatible : Nat → Nat → Bool) (k : Nat) : List Nat → Classes → Bool
  | [], groups => separate cell groups
  | v :: vs, groups =>
    separate cell groups &&
      ((reuse compatible v groups).any (possible cell compatible k vs) ||
       (decide (groups.length < k) && possible cell compatible k vs ([v] :: groups)))

private theorem hasLabel {R : List Nat → Nat → Prop} {gs ls g}
    (rel : List.Forall₂ R gs ls) (member : g ∈ gs) : ∃ l ∈ ls, R g l := by
  induction rel with
  | nil => simp at member
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨_,List.mem_cons_self ..,h⟩
    · obtain ⟨l,mem,yes⟩ := ih old
      exact ⟨l,List.mem_cons_of_mem _ mem,yes⟩

private theorem separates_models {I J : Type*} [DecidableEq I] [DecidableEq J] {cell : Nat → I × J}
    {good : Nat → Prop} {color : Nat → Nat}
    (unique : ∀ p q u v, good p → good q → good u → good v →
      color p = color q → color u = color v → (cell p).1 = (cell u).1 →
      (cell q).2 = (cell v).2 → color p = color u)
    {gs ls} (ag : List.Forall₂ (Coherent good color) gs ls) (nd : ls.Nodup) :
    separate cell gs = true := by
  induction ag with
  | nil => rfl
  | @cons group label rest labels first later ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    simp only [separate,Bool.and_eq_true,List.all_eq_true]
    refine ⟨?_,ih distinct⟩
    intro h hh
    obtain ⟨other,hm,second⟩ := hasLabel later hh
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨sameRow,sameCol⟩ := Bool.and_eq_true_iff.mp hit
    simp only [sharedLabel,List.any_eq_true,decide_eq_true_eq] at sameRow sameCol
    obtain ⟨p,hp,u,hu,ru⟩ := sameRow
    obtain ⟨q,hq,v,hv,cv⟩ := sameCol
    obtain ⟨pg,pc⟩ := first p hp
    obtain ⟨qg,qc⟩ := first q hq
    obtain ⟨ug,uc⟩ := second u hu
    obtain ⟨vg,vc⟩ := second v hv
    have eq := unique p q u v pg qg ug vg (pc.trans qc.symm) (uc.trans vc.symm) ru cv
    exact fresh ((pc.symm.trans (eq.trans uc)).symm ▸ hm)

private theorem model_possible {I J : Type*} [DecidableEq I] [DecidableEq J] {cell : Nat → I × J}
    {compatible good color k}
    (bound : ∀ v, good v → color v < k)
    (allowed : ∀ p q, good p → good q → color p = color q → compatible p q = true)
    (unique : ∀ p q u v, good p → good q → good u → good v →
      color p = color q → color u = color v → (cell p).1 = (cell u).1 →
      (cell q).2 = (cell v).2 → color p = color u) :
    ∀ {vs groups labels}, (∀ v ∈ vs, good v) →
      List.Forall₂ (Coherent good color) groups labels → labels.Nodup →
      (∀ x ∈ labels, x < k) → possible cell compatible k vs groups = true := by
  intro vs
  induction vs with
  | nil => intro _ _ _ agree nd _; exact separates_models unique agree nd
  | cons v vs ih =>
    intro groups labels yes agree nd bounded
    have hv := yes v (List.mem_cons_self ..)
    have tail (w) (hw : w ∈ vs) := yes w (List.mem_cons_of_mem v hw)
    simp only [possible,separates_models unique agree nd,Bool.true_and,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases used : color v ∈ labels
    · obtain ⟨next,hnext,ok⟩ := reuse_sound allowed hv agree used
      exact Or.inl (List.any_eq_true.mpr ⟨next,hnext,ih tail ok nd bounded⟩)
    · have distinct := List.nodup_cons.mpr ⟨used,nd⟩
      have le (x) (hx : x ∈ color v :: labels) : x < k :=
        (List.mem_cons.mp hx).elim (fun e => e ▸ bound v hv) (bounded x)
      have sub : (color v :: labels).toFinset ⊆ Finset.range k :=
        fun _ hx => Finset.mem_range.mpr (le _ (List.mem_toFinset.mp hx))
      have size := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup distinct,Finset.card_range,List.length_cons,← agree.length_eq] at size
      refine Or.inr ⟨by omega,ih tail (List.Forall₂.cons ?_ agree) distinct le⟩
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨hv,rfl⟩

/-- A partition into r rectangles gives a compatible coloring whose distinct
classes have disjoint rectangular hulls on every list of positive samples. -/
theorem partition_possible {I J : Type*} [DecidableEq I] [DecidableEq J]
    {A : I → J → Bool} {r k : Nat} (part : HasRectanglePartition A r) (budget : r ≤ k)
    (cell : Nat → I × J) (vs : List Nat) (positive : ∀ v ∈ vs, A (cell v).1 (cell v).2 = true) :
    possible cell (compatibleAt A cell) k vs [] = true := by
  classical
  obtain ⟨row,col,cover,disjoint⟩ := part
  let good (v : Nat) := A (cell v).1 (cell v).2 = true
  have existsLabel (v) (h : good v) := (cover _ _).mp h
  let label (v : Nat) (h : good v) : Fin r := (existsLabel v h).choose
  have hits (v) (h : good v) : row (cell v).1 (label v h) = true ∧ col (cell v).2 (label v h) = true :=
    (existsLabel v h).choose_spec
  let color (v : Nat) := if h : good v then (label v h).val else 0
  have eq (v) (h : good v) : color v = (label v h).val := dite_eq_left h
  have eqLabel {p q} (hp : good p) (hq : good q) (e : color p = color q) : label p hp = label q hq :=
    Fin.ext ((eq p hp).symm.trans (e.trans (eq q hq)))
  apply model_possible (color:=color) (good:=good) _ _ _ positive List.Forall₂.nil (by simp) (by simp)
  · intro v hv
    exact (eq v hv) ▸ (label v hv).isLt.trans_le budget
  · intro p q hp hq same
    have e := eqLabel hp hq same
    exact Bool.and_eq_true_iff.mpr
      ⟨(cover _ _).mpr ⟨label p hp,(hits p hp).1,e ▸ (hits q hq).2⟩,
       (cover _ _).mpr ⟨label q hq,(hits q hq).1,e.symm ▸ (hits p hp).2⟩⟩
  · intro p q u v hp hq hu hv pq uv ru cv
    have x := eqLabel hp hq pq
    have y := eqLabel hu hv uv
    have same : label p hp = label u hu := disjoint (cell p).1 (cell q).2 _ _
      (hits p hp).1 (x ▸ (hits q hq).2)
      (ru ▸ (hits u hu).1) (cv ▸ (y ▸ (hits v hv).2))
    exact (eq p hp).trans ((congrArg Fin.val same).trans (eq u hu).symm)

#print axioms partition_possible
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.PartitionColoring
