import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55272

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.not, [2]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [9, 14]⟩,
    ⟨.not, [15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55272

theorem PEqualNP.Outside.L_meta_55272 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2215355 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55272.circuit, PEqualNP.Outside.L_meta_55272.gates_ok, by decide, ?_⟩
  decide +kernel
