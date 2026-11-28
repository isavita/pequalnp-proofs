import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54832

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩], 12⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54832

theorem PEqualNP.Outside.L_meta_54832 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (815975359 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54832.circuit, PEqualNP.Outside.L_meta_54832.gates_ok, by decide, ?_⟩
  decide +kernel
