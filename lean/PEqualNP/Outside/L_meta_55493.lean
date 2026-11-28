import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55493

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 5]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [2, 12]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55493

theorem PEqualNP.Outside.L_meta_55493 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311102 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55493.circuit, PEqualNP.Outside.L_meta_55493.gates_ok, by decide, ?_⟩
  decide +kernel
