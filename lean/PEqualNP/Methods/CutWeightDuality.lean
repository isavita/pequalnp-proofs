import PEqualNP.Methods.SixSiteTensorWidth

namespace PEqualNP.Methods.CutWeightDuality

open PEqualNP.DiagonalRestriction PEqualNP.Methods.WeightedCutCapacity

/-- A feasible allocation of nonnegative prices to edges bounds every feasible
weighted sum of cut scores. Both index types may be arbitrary finite types. -/
theorem cut_weight_duality {S E : Type*} [Fintype S] [Fintype E]
    (cross : S → E → Bool) (score weight : S → ℝ) (price : E → ℝ)
    (nonneg : ∀ s, 0 ≤ weight s) (cost : ∀ e, 0 ≤ price e)
    (edgeBudget : ∀ e, edgeWeight cross weight e ≤ 1)
    (covers : ∀ s, score s ≤ ∑ e, if cross s e then price e else 0) :
    ∑ s, weight s * score s ≤ ∑ e, price e := by
  classical
  calc
    _ ≤ ∑ s, weight s * (∑ e, if cross s e then price e else 0) :=
      Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (covers s) (nonneg s))
    _ = ∑ e, price e * edgeWeight cross weight e := by
      simp only [edgeWeight,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro s _
      cases cross s e <;> simp [mul_comm]
    _ ≤ ∑ e, price e := Finset.sum_le_sum (fun e _ => by
      simpa using mul_le_mul_of_nonneg_left (edgeBudget e) (cost e))

end PEqualNP.Methods.CutWeightDuality
