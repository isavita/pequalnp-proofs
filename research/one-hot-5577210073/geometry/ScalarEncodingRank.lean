import CatalogCircuitRank
import IntegralRankSpecialization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open Module Submodule

private theorem span_rank_of_constant_sum {K V J : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f g : J → V) (s t : K)
    (constant : ∀ i j, f i + g i = f j + g j) :
    finrank K (span K (Set.range fun j => s • f j + t • g j)) ≤
      max (finrank K (span K (Set.range f))) (finrank K (span K (Set.range g))) := by
  classical
  let U := span K (Set.range f)
  let W := span K (Set.range g)
  let D := U ⊓ W
  let h := fun j => s • f j + t • g j
  change finrank K (span K (Set.range h)) ≤ max (finrank K U) (finrank K W)
  have hf (j : J) : f j ∈ U := subset_span (Set.mem_range_self j)
  have hg (j : J) : g j ∈ W := subset_span (Set.mem_range_self j)
  by_cases same : U = W
  · have small : span K (Set.range h) ≤ U := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact U.add_mem (U.smul_mem s (hf j)) (U.smul_mem t (same.symm ▸ hg j))
    exact (finrank_mono small).trans (le_max_left _ _)
  have nonempty : Nonempty J := by
    by_contra empty
    have noColumn (q : J → V) : Set.range q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨j,_⟩
      exact empty ⟨j⟩
    exact same (by simp [U,W,noColumn])
  obtain ⟨j₀⟩ := nonempty
  let L := span K ({h j₀} : Set V)
  have bound : span K (Set.range h) ≤ D ⊔ L := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have eq : f j - f j₀ = g j₀ - g j := sub_eq_sub_iff_add_eq_add.mpr (by
      simpa only [add_comm (g j₀) (f j₀)] using constant j j₀)
    have df : f j - f j₀ ∈ D := ⟨U.sub_mem (hf j) (hf j₀),eq ▸ W.sub_mem (hg j₀) (hg j)⟩
    have dg : g j - g j₀ ∈ D := by
      rw [← neg_sub (g j₀) (g j),← eq]
      exact D.neg_mem df
    have dh : h j - h j₀ ∈ D := by
      have mem := D.add_mem (D.smul_mem s df) (D.smul_mem t dg)
      change s • f j + t • g j - (s • f j₀ + t • g j₀) ∈ D
      convert mem using 1
      simp only [smul_sub]
      abel
    have base : h j₀ ∈ L := subset_span (Set.mem_singleton _)
    have moved : h j - h j₀ ∈ D ⊔ L := (show D ≤ D ⊔ L from le_sup_left) dh
    have fixed : h j₀ ∈ D ⊔ L := (show L ≤ D ⊔ L from le_sup_right) base
    change h j ∈ (D ⊔ L : Submodule K V)
    simpa only [sub_add_cancel] using (D ⊔ L).add_mem moved fixed
  have line : finrank K L ≤ 1 := (finrank_span_le_card ({h j₀} : Set V)).trans (by simp)
  have small := (finrank_mono bound).trans (finrank_add_le_finrank_add_finrank D L)
  have larger : finrank K D < max (finrank K U) (finrank K W) := by
    by_cases eq : D = U
    · have lt : D < W := lt_of_le_of_ne inf_le_right (fun both => same (eq.symm.trans both))
      exact (finrank_lt_finrank_of_lt lt).trans_le (le_max_right _ _)
    · have lt : D < U := lt_of_le_of_ne inf_le_left eq
      exact (finrank_lt_finrank_of_lt lt).trans_le (le_max_left _ _)
  omega

/-- The two indicator encodings attain the largest matrix rank obtainable by
assigning any two scalars to the entries of a rectangular Boolean table. -/
theorem scalar_encoding_rank_le {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (A : I → J → Bool) (code : Bool → K) :
    (Matrix.of (fun i j => code (A i j))).rank ≤
      max (Matrix.of (fun i j => if A i j then (1 : K) else 0)).rank
          (Matrix.of (fun i j => if A i j then (0 : K) else 1)).rank := by
  classical
  let f := fun j i => if A i j then (1 : K) else 0
  let g := fun j i => if A i j then (0 : K) else 1
  have constant : ∀ j k, f j + g j = f k + g k := by
    intro j k
    funext i
    cases hj : A i j <;> cases hk : A i k <;> simp [f,g,hj,hk]
  have same : (Matrix.of fun i j => code (A i j)).col =
      fun j => code true • f j + code false • g j := by
    funext j i
    cases h : A i j <;> simp [Matrix.col_apply, f,g,h]
  simp only [Matrix.rank_eq_finrank_span_cols]
  rw [same]
  exact span_rank_of_constant_sum f g _ _ constant

/-- The indicator of one of the two entries of a Boolean matrix. -/
def indicatorMatrix (K : Type*) [Zero K] [One K] {I J : Type*}
    (A : I → J → Bool) (b : Bool) : Matrix I J K :=
  Matrix.of fun i j => if A i j = b then 1 else 0

/-- Maximum of the rational ranks of the two indicator matrices. -/
noncomputable def rationalIndicatorRank {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → Bool) : Nat :=
  max (indicatorMatrix ℚ A true).rank (indicatorMatrix ℚ A false).rank

private theorem cast_indicatorMatrix {I J : Type*} (A : I → J → Bool) (b : Bool)
    (K : Type*) [Field K] :
    (indicatorMatrix ℤ A b).map (Int.castRingHom K) = indicatorMatrix K A b := by
  ext i j
  by_cases hit : A i j = b <;> simp [indicatorMatrix,Matrix.map_apply,hit]

private theorem indicator_rank_le_rational {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → Bool) (b : Bool) (K : Type*) [Field K] :
    (indicatorMatrix K A b).rank ≤ (indicatorMatrix ℚ A b).rank := by
  rw [← cast_indicatorMatrix A b K,← cast_indicatorMatrix A b ℚ]
  exact integer_matrix_rank_le_rational _ _

/-- A single rational calculation gives the optimal scalar-encoding rank
bound for every finite Boolean matrix, including rectangular matrices. -/
theorem scalar_rank_le_rational_indicator_rank {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (A : I → J → Bool) (code : Bool → K) :
    (Matrix.of (fun i j => code (A i j))).rank ≤ rationalIndicatorRank A := by
  have neg : indicatorMatrix K A false = Matrix.of (fun i j => if A i j then (0 : K) else 1) := by
    ext i j
    cases h : A i j <;> simp [indicatorMatrix,h]
  have both := scalar_encoding_rank_le A code
  change (Matrix.of (fun i j => code (A i j))).rank ≤ max (indicatorMatrix K A true).rank _ at both
  rw [← neg] at both
  exact both.trans (max_le_max (indicator_rank_le_rational A true K) (indicator_rank_le_rational A false K))

/-- Every positive-rank scalar encoding of a square Boolean table has
two-site spectral price bounded by its optimal rational indicator price. -/
theorem scalar_price_le_rational_indicator_price {I : Type} {K X : Type*} [Fintype I] [Field K]
    [PseudoMetricSpace X] (A : I → I → Bool) (code : Bool → K)
    (positive : 0 < (Matrix.of (fun i j => code (A i j))).rank)
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (Matrix.of (fun i j => code (A i j)))) p ≤
      dist (p 0) (p 1) * Real.logb 2 (rationalIndicatorRank A) := by
  rw [table_price_rank _ positive]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast positive)
    (by exact_mod_cast scalar_rank_le_rational_indicator_rank A code)

/-- A single rational indicator attains the maximum rank and the corresponding
price simultaneously at all two-site placements. -/
theorem rational_indicator_attains {I : Type} {X : Type*} [Fintype I] [PseudoMetricSpace X]
    (A : I → I → Bool) (positive : 0 < rationalIndicatorRank A) (P : SpectralPlacementPrices ℚ X) :
    ∃ b : Bool, (indicatorMatrix ℚ A b).rank = rationalIndicatorRank A ∧
      ∀ p : Fin 2 ↪ X, P.price (tableTensor (indicatorMatrix ℚ A b)) p =
        dist (p 0) (p 1) * Real.logb 2 (rationalIndicatorRank A) := by
  have choose : ∃ b : Bool, (indicatorMatrix ℚ A b).rank = rationalIndicatorRank A := by
    rcases le_total (indicatorMatrix ℚ A false).rank (indicatorMatrix ℚ A true).rank with hi | lo
    · exact ⟨true,(max_eq_left hi).symm⟩
    · exact ⟨false,(max_eq_right lo).symm⟩
  obtain ⟨b,h⟩ := choose
  refine ⟨b,h,fun p => ?_⟩
  rw [table_price_rank _ (h.symm ▸ positive),h]

namespace SixTable

/-- The fleet's two integral certificates compute the optimal rank for each
catalogued table across all coefficient fields and all scalar encodings. -/
theorem catalog_rational_indicator_rank {e : Entry} (member : e ∈ catalog) :
    rationalIndicatorRank (truthTable e.bits) = max (rankOver ℚ e false) (rankOver ℚ e true) := by
  have form (b : Bool) : indicatorMatrix ℚ (truthTable e.bits) (!b) = castTable ℚ (signedMatrix e.bits b) := by
    ext i j
    cases b <;> cases h : e.bits.testBit (6 * i.val + j.val) <;>
      simp [indicatorMatrix,castTable,signedMatrix,truthTable,h]
  unfold rationalIndicatorRank
  rw [show indicatorMatrix ℚ (truthTable e.bits) true = _ from form false,
      show indicatorMatrix ℚ (truthTable e.bits) false = _ from form true,
      catalog_rank member,catalog_rank member]

theorem optimal_catalog_scalar_rank {e : Entry} (member : e ∈ catalog) (K : Type*) [Field K]
    (code : Bool → K) :
    (Matrix.of (fun i j => code (truthTable e.bits i j))).rank ≤
      max (rankOver ℚ e false) (rankOver ℚ e true) := by
  rw [← catalog_rational_indicator_rank member]
  exact scalar_rank_le_rational_indicator_rank _ _

/-- The same rational signed catalogue gives an upper bound on the two-site
price of every positive-rank scalar encoding over every field. -/
theorem catalog_scalar_price_le {e : Entry} (member : e ∈ catalog) {K X : Type*}
    [Field K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X)
    (code : Bool → K) (positive : 0 < (Matrix.of (fun i j => code (truthTable e.bits i j))).rank) :
    P.price (tableTensor (Matrix.of (fun i j => code (truthTable e.bits i j)))) p ≤
      dist (p 0) (p 1) * Real.logb 2 (max (rankOver ℚ e false) (rankOver ℚ e true) : Nat) := by
  rw [table_price_rank _ positive]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast positive)
    (by exact_mod_cast optimal_catalog_scalar_rank member K code)

/-- One of the two rational indicator tensors attains this price bound at
every two-site placement in the given metric space. -/
theorem catalog_signed_price_attains {e : Entry} (member : e ∈ catalog) {X : Type*}
    [PseudoMetricSpace X] (P : SpectralPlacementPrices ℚ X) :
    ∃ b : Bool, ∀ p : Fin 2 ↪ X, P.price (tableTensor (castTable ℚ (signedMatrix e.bits b))) p =
      dist (p 0) (p 1) * Real.logb 2 (max (rankOver ℚ e false) (rankOver ℚ e true) : Nat) := by
  rcases le_total (rankOver ℚ e false) (rankOver ℚ e true) with hi | lo
  · exact ⟨true, fun p => by rw [catalog_price member, max_eq_right hi]⟩
  · exact ⟨false, fun p => by rw [catalog_price member, max_eq_left lo]⟩

end SixTable
#print axioms scalar_encoding_rank_le
#print axioms scalar_rank_le_rational_indicator_rank
#print axioms scalar_price_le_rational_indicator_price
#print axioms rational_indicator_attains
#print axioms SixTable.catalog_rational_indicator_rank
#print axioms SixTable.optimal_catalog_scalar_rank
#print axioms SixTable.catalog_scalar_price_le
#print axioms SixTable.catalog_signed_price_attains
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
