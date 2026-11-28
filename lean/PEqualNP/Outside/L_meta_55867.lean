import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55867

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [6, 10]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55867

theorem PEqualNP.Outside.L_meta_55867 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270583212 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55867.circuit, PEqualNP.Outside.L_meta_55867.gates_ok, by decide, ?_⟩
  decide +kernel
