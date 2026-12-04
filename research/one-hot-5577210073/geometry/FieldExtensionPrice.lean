import IntegralRankSpecialization
import MatrixPrice

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates

/-- Extending the coefficient field of a nonzero two-site matrix tensor preserves its price at every placement. -/
theorem field_extension_price {I : Type} [Fintype I] {K L X : Type*}
    [Field K] [Field L] [PseudoMetricSpace X] (f : K →+* L) (M : Matrix I I K)
    (nonzero : 0 < M.rank) (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices L X)
    (p : Fin 2 ↪ X) : Q.price (tableTensor (M.map f)) p = P.price (tableTensor M) p := by
  have eq := field_extension_rank f M
  rw [table_price_rank _ (eq ▸ nonzero),table_price_rank _ nonzero,eq]

#print axioms field_extension_price
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates
