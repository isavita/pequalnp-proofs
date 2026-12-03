import PhysicalThirteen
import Upper14

namespace SixInput128114

open PEqualNP.MetaComplexity

/-- The minimum number of AND/OR/NOT gates for this six-input table lies in [13,14]. -/
theorem checked_range :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (12604639589583310928 : ℕ).testBit (tableIndex x)) 14 ∧
    ∀ k : ℕ, HasCircuitSize 6 (fun x : Fin 6 → Bool => (12604639589583310928 : ℕ).testBit (tableIndex x)) k → 13 ≤ k :=
  ⟨PEqualNP.Outside.V_meta_128114_aux.upper14, at_least_13⟩

end SixInput128114
