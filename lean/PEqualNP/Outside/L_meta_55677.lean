import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55677

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [8, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55677

theorem PEqualNP.Outside.L_meta_55677 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6409142 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55677.circuit, PEqualNP.Outside.L_meta_55677.gates_ok, by decide, ?_⟩
  decide +kernel
