import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54806

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.not, [14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_54806

theorem PEqualNP.Outside.L_meta_54806 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279071167 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_54806.circuit, PEqualNP.Outside.L_meta_54806.gates_ok, by decide, ?_⟩
  decide +kernel
