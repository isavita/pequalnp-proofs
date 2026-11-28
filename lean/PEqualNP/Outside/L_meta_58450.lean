import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58450

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.not, [16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_58450

theorem PEqualNP.Outside.L_meta_58450 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164925 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_58450.circuit, PEqualNP.Outside.L_meta_58450.gates_ok, by decide, ?_⟩
  decide +kernel
