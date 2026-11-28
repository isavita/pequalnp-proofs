import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58767

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 0]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [13, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58767

theorem PEqualNP.Outside.L_meta_58767 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274893623 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58767.circuit, PEqualNP.Outside.L_meta_58767.gates_ok, by decide, ?_⟩
  decide +kernel
