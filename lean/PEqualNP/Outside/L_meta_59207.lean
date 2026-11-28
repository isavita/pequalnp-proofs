import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59207

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_59207

theorem PEqualNP.Outside.L_meta_59207 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270699710 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59207.circuit, PEqualNP.Outside.L_meta_59207.gates_ok, by decide, ?_⟩
  decide +kernel
