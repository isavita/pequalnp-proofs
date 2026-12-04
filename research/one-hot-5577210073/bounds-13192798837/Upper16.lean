import RootEngine
namespace PEqualNP.Outside.V_meta_125004_aux
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def circuit16 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.or, [15, 13]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.or, [3, 17]⟩,
    ⟨.or, [14, 13]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.and, [18, 21]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.or, [24, 25]⟩,
    ⟨.or, [26, 23]⟩], 27⟩

theorem circuit16_upper :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 16 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13192798837 (6 * i.val + j.val)) C := by
  refine ⟨circuit16, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, circuit16]
  · intro j hj
    change j < 16 at hj
    interval_cases j <;> simp [PEqualNP.MetaComplexity.NestedCover.gateAt, circuit16]
#print axioms circuit16_upper
end PEqualNP.Outside.V_meta_125004_aux
