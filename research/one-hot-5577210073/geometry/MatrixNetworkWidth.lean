import MatrixPrice
import SubsetSumPrices
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates
open SiteTensor
noncomputable section

/-- A square coefficient matrix placed between two specified vertices. -/
structure MatrixEdge (I : Type) (K : Type*) [Field K] where
  dimension : Nat
  coefficients : Matrix (Fin dimension) (Fin dimension) K
  endpoints : Fin 2 ↪ I

variable {I : Type} [Fintype I] [Nontrivial I] {K : Type*} [Field K]

def edgeTensor (e : MatrixEdge I K) : Raw.{0} I K :=
  (tableTensor e.coefficients).group e.endpoints

/-- The edge tensors share vertices by grouping their legs and taking tensor
products. Parallel edges are separate factors. -/
def matrixNetwork : List (MatrixEdge I K) → Raw.{0} I K
  | [] => Raw.one I K
  | e :: rest => (edgeTensor e).mul (matrixNetwork rest)

omit [Fintype I] [Nontrivial I] in
private theorem edge_nonzero (e : MatrixEdge I K) (positive : 0 < e.coefficients.rank) :
    (edgeTensor e).coeff ≠ 0 := by
  apply (Raw.group_ne_zero_iff _ _).mpr
  intro zero
  have gone : e.coefficients = 0 := by
    apply Matrix.ext
    intro i j
    exact congrFun zero (![i,j] : Fin 2 → Fin e.dimension)
  rw [gone, Matrix.rank_zero] at positive
  exact Nat.lt_irrefl 0 positive

omit [Fintype I] [Nontrivial I] in
private theorem product_nonzero (U V : Raw.{0} I K) (hu : U.coeff ≠ 0) (hv : V.coeff ≠ 0) :
    (U.mul V).coeff ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hu
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hv
  intro zero
  exact mul_ne_zero hx hy (congrFun zero (fun i => (x i,y i)))

omit [Fintype I] [Nontrivial I] in
private theorem unit_nonzero : (Raw.one.{0} I K).coeff ≠ 0 :=
  fun zero => one_ne_zero (congrFun zero (fun _ => PUnit.unit))

omit [Fintype I] [Nontrivial I] in
private theorem network_nonzero (es : List (MatrixEdge I K))
    (positive : ∀ e ∈ es, 0 < e.coefficients.rank) : (matrixNetwork es).coeff ≠ 0 := by
  induction es with
  | nil => exact unit_nonzero
  | cons e rest ih =>
    exact product_nonzero _ _ (edge_nonzero e (positive e (by simp)))
      (ih (fun f hf => positive f (List.mem_cons_of_mem e hf)))

/-- The price of a finite network of independent matrix tensors is the sum of
the edge lengths weighted by the base-two logarithms of their field ranks. -/
theorem matrix_network_price {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices K X)
    (p : I ↪ X) (es : List (MatrixEdge I K)) (positive : ∀ e ∈ es, 0 < e.coefficients.rank) :
    P.price (matrixNetwork es) p =
      (es.map fun e => dist (p (e.endpoints 0)) (p (e.endpoints 1)) * Real.logb 2 e.coefficients.rank).sum := by
  obtain ⟨φ, eval⟩ := P.normalized p
  induction es with
  | nil =>
    change P.price (Raw.one I K) p = 0
    rw [eval _ unit_nonzero, ofRaw_one, φ.property.2.1]
    simp
  | cons e rest ih =>
    have thisRank := positive e (by simp)
    have later : ∀ f ∈ rest, 0 < f.coefficients.rank := fun f hf => positive f (List.mem_cons_of_mem e hf)
    have a := edge_nonzero e thisRank
    have b := network_nonzero rest later
    have add : P.price ((edgeTensor e).mul (matrixNetwork rest)) p =
        P.price (edgeTensor e) p + P.price (matrixNetwork rest) p := by
      rw [eval _ (product_nonzero _ _ a b), eval _ a, eval _ b]
      exact rawLogPrice_mul φ _ _ _ a b
    have edge : P.price (edgeTensor e) p =
        dist (p (e.endpoints 0)) (p (e.endpoints 1)) * Real.logb 2 e.coefficients.rank := by
      rw [edgeTensor, ← P.group]
      exact table_price_rank e.coefficients thisRank P (e.endpoints.trans p)
    simpa only [matrixNetwork,List.map_cons,List.sum_cons,edge,ih later] using add

/-- Weight each oriented edge vector by its log rank. The normalized Gaussian
mean width of their subset sums is the exact network price on a Euclidean flat. -/
theorem matrix_network_mean_width {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (embed : E → X) (isometry : Isometry embed)
    (p : I ↪ E) (es : List (MatrixEdge I K)) (positive : ∀ e ∈ es, 0 < e.coefficients.rank) :
    let vectors := es.map fun e =>
      Real.logb 2 e.coefficients.rank • (p (e.endpoints 0) - p (e.endpoints 1))
    P.price (matrixNetwork es) (embed ∘ p) = meanWidth (subsetSums vectors) (subsetSums_nonempty vectors) := by
  let placed : I ↪ X := ⟨embed ∘ p, isometry.injective.comp p.injective⟩
  change P.price (matrixNetwork es) placed = _
  rw [matrix_network_price P placed es positive, meanWidth_subsetSums]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  have logpos : 0 ≤ Real.logb 2 e.coefficients.rank :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast positive e he)
  change dist (embed (p (e.endpoints 0))) (embed (p (e.endpoints 1))) * Real.logb 2 _ = _
  rw [isometry.dist_eq, dist_eq_norm]
  simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg logpos, mul_comm]

#print axioms matrix_network_price
#print axioms matrix_network_mean_width
end
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
