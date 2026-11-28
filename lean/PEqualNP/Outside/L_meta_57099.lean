import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57099

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [13, 15]⟩], 16⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_57099

theorem PEqualNP.Outside.L_meta_57099 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181561 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57099.circuit, PEqualNP.Outside.L_meta_57099.gates_ok, by decide, ?_⟩
  decide +kernel
