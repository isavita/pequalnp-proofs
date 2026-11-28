import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58858

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [2, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58858

theorem PEqualNP.Outside.L_meta_58858 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164513 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58858.circuit, PEqualNP.Outside.L_meta_58858.gates_ok, by decide, ?_⟩
  decide +kernel
