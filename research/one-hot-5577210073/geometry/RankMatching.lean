import IntegralRankSpecialization

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- Rank counts nonzero entries that can be selected in distinct rows and distinct columns. -/
theorem exists_support_matching {I J K : Type*} [Fintype I] [Fintype J] [Field K] (A : Matrix I J K) :
    ∃ (row : Fin A.rank ↪ I) (col : Fin A.rank ↪ J), ∀ i, A (row i) (col i) ≠ 0 := by
  classical
  obtain ⟨r,c,h⟩ := exists_nonzero_minor A
  have ri : Function.Injective r := by
    intro i j eq
    by_contra ne
    apply h
    apply Matrix.det_zero_of_row_eq ne
    exact congrArg (fun v => fun t => A v (c t)) eq
  have ci : Function.Injective c := by
    intro i j eq
    by_contra ne
    apply h
    apply Matrix.det_zero_of_column_eq ne
    exact fun t => congrArg (fun v => A (r t) v) eq
  rw [Matrix.det_apply] at h
  obtain ⟨σ,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have prod : (∏ i, A (r (σ i)) (c i)) ≠ 0 := fun z => nz (by change _ • (∏ i, A (r (σ i)) (c i)) = 0; rw [z,smul_zero])
  exact ⟨⟨r ∘ σ,ri.comp σ.injective⟩,⟨c,ci⟩,fun i => (Finset.prod_ne_zero_iff.mp prod) i (Finset.mem_univ _)⟩

#print axioms exists_support_matching
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
