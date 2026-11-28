import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57682

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.or, [14, 15]⟩,
    ⟨.not, [16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57682

theorem PEqualNP.Outside.L_meta_57682 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270715577 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57682.circuit, PEqualNP.Outside.L_meta_57682.gates_ok, by decide, ?_⟩
  decide +kernel
