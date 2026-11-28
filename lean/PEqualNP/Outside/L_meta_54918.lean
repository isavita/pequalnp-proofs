import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54918

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54918

theorem PEqualNP.Outside.L_meta_54918 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50600 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54918.circuit, PEqualNP.Outside.L_meta_54918.gates_ok, by decide, ?_⟩
  decide +kernel
