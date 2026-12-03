import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tensor products of Boolean communication matrices

A communication matrix specifies which row and column pairs are accepted. Taking
independent factors accepts a tuple precisely when every coordinate accepts.
The input and output alphabets can differ between factors. A rectangle cover can
overlap.

The rank calculation implements the multiplicative flattening rank in
[§2.1 of *Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L22-L31).
For Boolean covers, each factor supplies an additional combinatorial witness of optimality.
-/

namespace PEqualNP.TensorRectangleCertificate

open scoped BigOperators

/-- The zero-one matrix of a Boolean table, with coefficients in `K`. -/
def incidence (K : Type*) [Zero K] [One K] {X Y : Type*}
    (A : X → Y → Bool) : Matrix X Y K :=
  fun x y => if A x y then 1 else 0

/-- The table for a finite family of independent, possibly different, inputs. -/
def tableProduct {I : Type*} [Fintype I] {X Y : I → Type*}
    (A : ∀ i, X i → Y i → Bool) (x : ∀ i, X i) (y : ∀ i, Y i) : Bool :=
  decide (∀ i, A i (x i) (y i) = true)

/-- The accepted cells are exactly the union of the given rectangles. -/
def Covers {X Y C : Type*} (A : X → Y → Bool) (left : C → Set X)
    (right : C → Set Y) : Prop :=
  ∀ x y, A x y = true ↔ ∃ c, x ∈ left c ∧ y ∈ right c

/-- A cover of size `q` and a fooling set of the same size. For two distinct
marked cells, at least one of their two crossed cells must be rejected. -/
structure RectangleCertificate {X Y : Type*} (A : X → Y → Bool) (q : ℕ) where
  left : Fin q → Set X
  right : Fin q → Set Y
  cover : Covers A left right
  row : Fin q → X
  col : Fin q → Y
  marked : ∀ j, A (row j) (col j) = true
  separate : ∀ j k, A (row j) (col k) = true → A (row k) (col j) = true → j = k

/-- A cover of size `q` exists, and every cover has at least `q` rectangles. -/
def HasCoverNumber {X Y : Type*} (A : X → Y → Bool) (q : ℕ) : Prop :=
  (∃ (left : Fin q → Set X) (right : Fin q → Set Y), Covers A left right) ∧
    ∀ (k : ℕ) (left : Fin k → Set X) (right : Fin k → Set Y), Covers A left right → q ≤ k

private def matrixProduct {I K : Type*} [Fintype I] [CommMonoid K] {X Y : I → Type*}
    (A : ∀ i, Matrix (X i) (Y i) K) : Matrix (∀ i, X i) (∀ i, Y i) K :=
  fun x y => ∏ i, A i (x i) (y i)

private lemma matrixProduct_mul {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    {X Y Z : I → Type*} [∀ i, Fintype (Y i)]
    (A : ∀ i, Matrix (X i) (Y i) K) (B : ∀ i, Matrix (Y i) (Z i) K) :
    matrixProduct (fun i => A i * B i) = matrixProduct A * matrixProduct B := by
  classical
  ext x y
  change (∏ i, ∑ j, A i (x i) j * B i j (y i)) =
    ∑ z : (∀ i, Y i), (∏ i, A i (x i) (z i)) * (∏ i, B i (z i) (y i))
  simp_rw [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i j => A i (x i) j * B i j (y i))

private lemma matrixProduct_one {I K : Type*} [Fintype I] [DecidableEq I] [CommSemiring K]
    {X : I → Type*} [∀ i, DecidableEq (X i)] :
    matrixProduct (fun i => (1 : Matrix (X i) (X i) K)) = 1 := by
  ext x y
  simp only [matrixProduct, Matrix.one_apply, Fintype.prod_boole, funext_iff]

private lemma split_rank_factorization {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]
    (A : Matrix X Y K) :
    ∃ (L : Matrix X (Fin A.rank) K) (R : Matrix (Fin A.rank) Y K)
      (leftInv : Matrix (Fin A.rank) X K) (rightInv : Matrix Y (Fin A.rank) K),
      A = L * R ∧ leftInv * L = 1 ∧ R * rightInv = 1 := by
  classical
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    (Module.finBasis K (LinearMap.range f)).equivFun
  let l : (Fin A.rank → K) →ₗ[K] (X → K) := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let r : (Y → K) →ₗ[K] (Fin A.rank → K) := e.toLinearMap.comp f.rangeRestrict
  have hl : Function.Injective l := Subtype.val_injective.comp e.symm.injective
  have hr : Function.Surjective r := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨li, hli⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  obtain ⟨ri, hri⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hcomp : l.comp r = f := by
    apply LinearMap.ext
    intro x
    change (↑(e.symm (e (f.rangeRestrict x))) : X → K) = f x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, LinearMap.toMatrix' li,
    LinearMap.toMatrix' ri, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hcomp]
    change A = LinearMap.toMatrix' (Matrix.toLin' A)
    simp
  · rw [← LinearMap.toMatrix'_comp, hli, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hri, LinearMap.toMatrix'_id]

private lemma matrixProduct_rank {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {X Y : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (A : ∀ i, Matrix (X i) (Y i) K) :
    (matrixProduct A).rank = ∏ i, (A i).rank := by
  classical
  choose L R Li Ri factors linv rinv using fun i => split_rank_factorization (A i)
  have ht : matrixProduct A = matrixProduct L * matrixProduct R := by
    rw [← matrixProduct_mul]
    exact congrArg matrixProduct (funext factors)
  have hi : matrixProduct Li * matrixProduct A * matrixProduct Ri = 1 := by
    rw [ht, ← Matrix.mul_assoc, ← matrixProduct_mul, funext linv, matrixProduct_one,
      Matrix.one_mul, ← matrixProduct_mul, funext rinv, matrixProduct_one]
  apply Nat.le_antisymm
  · calc
      (matrixProduct A).rank = _ := congrArg Matrix.rank ht
      _ ≤ (matrixProduct L).rank := Matrix.rank_mul_le_left _ _
      _ ≤ ∏ i, (A i).rank := by simpa using Matrix.rank_le_card_width (matrixProduct L)
  · calc
      (∏ i, (A i).rank) =
          (1 : Matrix (∀ i, Fin (A i).rank) (∀ i, Fin (A i).rank) K).rank := by simp
      _ = _ := congrArg Matrix.rank hi.symm
      _ ≤ (matrixProduct Li * matrixProduct A).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (matrixProduct A).rank := Matrix.rank_mul_le_right _ _

private lemma product_cover_number {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    (A : ∀ i, X i → Y i → Bool) (q : I → ℕ) (cert : ∀ i, RectangleCertificate (A i) (q i)) :
    HasCoverNumber (tableProduct A) (∏ i, q i) := by
  classical
  let labels : (∀ i, Fin (q i)) ≃ Fin (∏ i, q i) := Fintype.equivFinOfCardEq (by simp)
  constructor
  · refine ⟨fun c => {x | ∀ i, x i ∈ (cert i).left (labels.symm c i)},
      fun c => {y | ∀ i, y i ∈ (cert i).right (labels.symm c i)}, ?_⟩
    intro x y
    change decide (∀ i, A i (x i) (y i) = true) = true ↔
      ∃ c, (∀ i, x i ∈ (cert i).left (labels.symm c i)) ∧
        (∀ i, y i ∈ (cert i).right (labels.symm c i))
    rw [decide_eq_true_eq]
    constructor
    · intro h
      choose label hx hy using fun i => ((cert i).cover (x i) (y i)).mp (h i)
      exact ⟨labels label, by simpa using hx, by simpa using hy⟩
    · rintro ⟨c, hx, hy⟩ i
      exact ((cert i).cover _ _).mpr ⟨_, hx i, hy i⟩
  · intro k left right cover
    let row (j : ∀ i, Fin (q i)) (i : I) := (cert i).row (j i)
    let col (j : ∀ i, Fin (q i)) (i : I) := (cert i).col (j i)
    have marked (j : ∀ i, Fin (q i)) : tableProduct A (row j) (col j) = true :=
      decide_eq_true (fun i => (cert i).marked (j i))
    choose rect member using fun j => (cover (row j) (col j)).mp (marked j)
    have injective : Function.Injective rect := by
      intro j k eq
      have hjk : tableProduct A (row j) (col k) = true :=
        (cover _ _).mpr ⟨rect j, (member j).1, eq ▸ (member k).2⟩
      have hkj : tableProduct A (row k) (col j) = true :=
        (cover _ _).mpr ⟨rect k, (member k).1, eq.symm ▸ (member j).2⟩
      funext i
      exact (cert i).separate _ _ (of_decide_eq_true hjk i) (of_decide_eq_true hkj i)
    simpa using Fintype.card_le_of_injective rect injective

/-- Over every field, the incidence rank of a product of independent Boolean tables
is the product of their incidence ranks. If each factor has a cover and a fooling set
of matching size, the product also has exact rectangle-cover number equal to the
product of those sizes. For an empty family both quantities equal one. -/
theorem tensorProduct_certificates (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (A : ∀ i, X i → Y i → Bool) :
    (incidence K (tableProduct A)).rank = (∏ i, (incidence K (A i)).rank) ∧
      ∀ (q : I → ℕ), (∀ i, RectangleCertificate (A i) (q i)) →
        HasCoverNumber (tableProduct A) (∏ i, q i) := by
  have entries : incidence K (tableProduct A) = matrixProduct (fun i => incidence K (A i)) := by
    ext x y
    simp [incidence, tableProduct, matrixProduct, Fintype.prod_boole]
  exact ⟨entries ▸ matrixProduct_rank _, product_cover_number A⟩

end PEqualNP.TensorRectangleCertificate
