import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58754

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [2, 0]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58754

theorem PEqualNP.Outside.L_meta_58754 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274877114 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58754.circuit, PEqualNP.Outside.L_meta_58754.gates_ok, by decide, ?_⟩
  decide +kernel
