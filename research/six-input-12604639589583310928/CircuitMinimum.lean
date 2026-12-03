import ExactLower
import Upper14

namespace SixInput128114

/-- The exact minimum number of AND/OR/NOT gates on the six ordinary input bits. -/
theorem circuit_minimum : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12604639589583310928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12604639589583310928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128114_aux.upper14, Certificates.minimum_fourteen⟩

#print axioms circuit_minimum

end SixInput128114
