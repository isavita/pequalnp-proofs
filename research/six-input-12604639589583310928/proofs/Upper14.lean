import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128114_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness14 : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [5, 4]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.and, [11, 0]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [16, 1]⟩,
    ⟨.and, [15, 9]⟩,
    ⟨.or, [18, 17]⟩], 19⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (12604639589583310928 : ℕ).testBit (tableIndex x)) 14 := by
  refine ⟨witness14, by simp [FanInTwo, witness14], by decide, ?_⟩
  decide +kernel

end PEqualNP.Outside.V_meta_128114_aux
