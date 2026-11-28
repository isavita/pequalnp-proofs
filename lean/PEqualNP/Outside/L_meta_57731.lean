import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57731

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [7, 11]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.not, [15]⟩,
    ⟨.and, [12, 16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57731

theorem PEqualNP.Outside.L_meta_57731 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (277057469 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57731.circuit, PEqualNP.Outside.L_meta_57731.gates_ok, by decide, ?_⟩
  decide +kernel
