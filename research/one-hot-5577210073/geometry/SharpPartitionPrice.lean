import RectanglePartitionPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- A k-entry diagonal together with an empty row and an empty column. -/
def puncturedDiagonal (k : Nat) : Option (Fin k) → Option (Fin k) → Bool
  | some i,some j => decide (i=j)
  | _,_ => false

theorem punctured_partition (k : Nat) : HasRectanglePartition (puncturedDiagonal k) k := by
  refine ⟨fun i e => decide (i=some e),fun j e => decide (j=some e),?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [puncturedDiagonal,eq_comm]
  · intro i j a b ra _ rb _
    exact Option.some.inj ((of_decide_eq_true ra).symm.trans (of_decide_eq_true rb))

/-- The complement of the punctured diagonal has full rank over every field.
Subtracting row i from the extra row recovers coordinate i. -/
theorem punctured_complement_rank (k : Nat) (K : Type*) [Field K] :
    (indicatorMatrix K (puncturedDiagonal k) false).rank = k+1 := by
  classical
  let M := indicatorMatrix K (puncturedDiagonal k) false
  have difference (v : Option (Fin k) → K) (i : Fin k) :
      M.mulVec v none - M.mulVec v (some i) = v (some i) := by
    change (∑ j, M none j * v j) - (∑ j, M (some i) j * v j) = v (some i)
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single (some i)]
    · simp [M,indicatorMatrix,puncturedDiagonal]
    · intro b _ bad
      cases b with
      | none => simp [M,indicatorMatrix,puncturedDiagonal]
      | some j =>
        have diff : i ≠ j := fun eq => bad (congrArg some eq.symm)
        simp [M,indicatorMatrix,puncturedDiagonal,diff]
    · simp
  have total (v : Option (Fin k) → K) : M.mulVec v none = v none + ∑ i, v (some i) := by
    change (∑ j, M none j * v j) = _
    rw [Fintype.sum_option]
    simp [M,indicatorMatrix,puncturedDiagonal]
  have inj : Function.Injective M.mulVec := by
    intro x y eq
    have coord (i : Fin k) : x (some i) = y (some i) := by
      rw [←difference x i,←difference y i,eq]
    funext j
    cases j with
    | some i => exact coord i
    | none =>
      have all := congrFun eq none
      rw [total,total,Finset.sum_congr rfl (fun i _ => coord i)] at all
      exact add_right_cancel all
  change M.rank = k+1
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_eq_card_basis (Pi.basisFun K _)]
  simp

/-- The partition price bound is attained at every integer budget and
placement by the same two-scalar encoding over every field. -/
theorem punctured_partition_price (k : Nat) {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (indicatorMatrix K (puncturedDiagonal k) false)) p =
      dist (p 0) (p 1) * Real.logb 2 (k+1) := by
  have full := punctured_complement_rank k K
  have pos : 0 < (indicatorMatrix K (puncturedDiagonal k) false).rank := by omega
  rw [table_price_rank _ pos,full]
  simp

#print axioms punctured_partition
#print axioms punctured_complement_rank
#print axioms punctured_partition_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
