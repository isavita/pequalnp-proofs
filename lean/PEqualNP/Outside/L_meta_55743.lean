import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55743

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [3, 12]⟩,
    ⟨.or, [11, 13]⟩], 14⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55743

theorem PEqualNP.Outside.L_meta_55743 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6524478 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55743.circuit, PEqualNP.Outside.L_meta_55743.gates_ok, by decide, ?_⟩
  decide +kernel
