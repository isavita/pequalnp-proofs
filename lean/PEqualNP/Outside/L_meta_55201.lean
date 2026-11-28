import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55201

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [5, 2]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.or, [0, 10]⟩,
    ⟨.and, [7, 11]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55201

theorem PEqualNP.Outside.L_meta_55201 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198845 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55201.circuit, PEqualNP.Outside.L_meta_55201.gates_ok, by decide, ?_⟩
  decide +kernel
