import ScalarEncodingRank
import Mathlib.LinearAlgebra.Matrix.Block

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- A union of k combinatorial rectangles, allowing overlaps. Rows and
columns record the rectangles to which they belong. -/
def HasRectangleCover {I J : Type*} (A : I → J → Bool) (k : Nat) : Prop :=
  ∃ (row : I → Fin k → Bool) (col : J → Fin k → Bool),
    ∀ i j, A i j = true ↔ ∃ e, row i e = true ∧ col j e = true

/-- All scalar encodings of a table covered by k rectangles factor through
its at most 2^k row membership patterns, over any field. -/
theorem scalar_rank_le_rectangle_cover {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {A : I → J → Bool} {k : Nat} (cover : HasRectangleCover A k) (code : Bool → K) :
    (Matrix.of fun i j => code (A i j)).rank ≤ 2^k := by
  classical
  obtain ⟨row,col,ok⟩ := cover
  let D : Matrix (Fin k → Bool) J K := fun s j => code (decide (∃ e, s e = true ∧ col j e = true))
  have factor : (Matrix.of fun i j => code (A i j)) = D.submatrix row id := by
    ext i j
    apply congrArg code
    have eq := ok i j
    change A i j = decide (∃ e, row i e = true ∧ col j e = true)
    cases h : A i j <;> simp_all
  rw [factor]
  exact (Matrix.rank_submatrix_le _ _ _).trans (by simpa using D.rank_le_card_height)

/-- The largest rank over all fields and all two-scalar codes is at most
the number of subsets of the rectangles in a cover. -/
theorem optimal_rank_le_rectangle_cover {I J : Type*} [Fintype I] [Fintype J]
    {A : I → J → Bool} {k : Nat} (cover : HasRectangleCover A k) : rationalIndicatorRank A ≤ 2^k := by
  apply max_le
  · exact scalar_rank_le_rectangle_cover cover (fun b => if b = true then (1:ℚ) else 0)
  · exact scalar_rank_le_rectangle_cover cover (fun b => if b = false then (1:ℚ) else 0)

/-- On a two-site placement, each covering rectangle contributes at most the
distance between the two sites to the positive-rank scalar price. -/
theorem scalar_price_le_rectangle_cover {I : Type} [Fintype I] {K X : Type*}
    [Field K] [PseudoMetricSpace X] {A : I → I → Bool} {k : Nat} (cover : HasRectangleCover A k)
    (code : Bool → K) (positive : 0 < (Matrix.of (fun i j => code (A i j))).rank)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (Matrix.of fun i j => code (A i j))) p ≤ dist (p 0) (p 1) * k := by
  rw [table_price_rank _ positive]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  have b := scalar_rank_le_rectangle_cover cover code
  have log := Real.logb_le_logb_of_le (b := (2:ℝ)) (by norm_num) (by exact_mod_cast positive)
    (show ((Matrix.of (fun i j => code (A i j))).rank : ℝ) ≤ 2^k by exact_mod_cast b)
  simpa [Real.logb_pow,Real.logb_self_eq_one] using log

/-- The Boolean table checks whether some bit of the row is absent in the
column, on the full k-dimensional cube. -/
def noncontainmentTable (k : Nat) (i j : Fin (2^k)) : Bool :=
  decide (∃ e : Fin k, i.val.testBit e = true ∧ j.val.testBit e = false)

theorem noncontainment_has_cover (k : Nat) : HasRectangleCover (noncontainmentTable k) k := by
  refine ⟨fun i e => i.val.testBit e, fun j e => !j.val.testBit e, ?_⟩
  intro i j
  simp [noncontainmentTable]

/-- With numeric binary order, the zero indicator is an upper triangular
subset-incidence matrix with diagonal one. This works in every characteristic. -/
theorem noncontainment_zero_rank (k : Nat) (K : Type*) [Field K] :
    (indicatorMatrix K (noncontainmentTable k) false).rank = 2^k := by
  classical
  let Z := indicatorMatrix K (noncontainmentTable k) false
  have diag (i : Fin (2^k)) : Z i i = 1 := by
    simp [Z,indicatorMatrix,noncontainmentTable]
  have triangular : Z.IsUpperTriangular := by
    intro i j lt
    have sep : ∃ e : Fin k, i.val.testBit e = true ∧ j.val.testBit e = false := by
      by_contra none
      have weak : i.val ≤ j.val := by
        apply Nat.le_of_testBit
        intro e yes
        by_cases he : e < k
        · cases h : j.val.testBit e
          · exact False.elim (none ⟨⟨e,he⟩,yes,h⟩)
          · rfl
        · have low : i.val < 2^e := i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          simp [Nat.testBit_lt_two_pow low] at yes
      exact (not_le_of_gt lt) weak
    simp [Z,indicatorMatrix,noncontainmentTable,sep]
  have determinant : Z.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular triangular]
    simp [diag]
  have unit : IsUnit Z := (Matrix.isUnit_iff_isUnit_det _).mpr (determinant ▸ isUnit_one)
  simpa [Z] using Matrix.rank_of_isUnit Z unit

/-- The cover-size bound is attained for every k, over every field. -/
theorem noncontainment_price (k : Nat) {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (indicatorMatrix K (noncontainmentTable k) false)) p =
      dist (p 0) (p 1) * k := by
  have rank := noncontainment_zero_rank k K
  have pos : 0 < (indicatorMatrix K (noncontainmentTable k) false).rank := rank.symm ▸ Nat.two_pow_pos _
  rw [table_price_rank _ pos,rank]
  simp [Real.logb_pow,Real.logb_self_eq_one]

/-- Fewer than k rectangles cannot cover the noncontainment table. -/
theorem noncontainment_cover_minimum {k r : Nat} (cover : HasRectangleCover (noncontainmentTable k) r) :
    k ≤ r := by
  have bound := scalar_rank_le_rectangle_cover cover (fun b => if b = false then (1:ℚ) else 0)
  change (indicatorMatrix ℚ (noncontainmentTable k) false).rank ≤ 2^r at bound
  rw [noncontainment_zero_rank] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

#print axioms scalar_rank_le_rectangle_cover
#print axioms optimal_rank_le_rectangle_cover
#print axioms scalar_price_le_rectangle_cover
#print axioms noncontainment_has_cover
#print axioms noncontainment_zero_rank
#print axioms noncontainment_price
#print axioms noncontainment_cover_minimum
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
