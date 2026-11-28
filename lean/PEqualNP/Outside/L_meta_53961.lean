import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53961

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [10, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_53961

theorem PEqualNP.Outside.L_meta_53961 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (117438 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_53961.circuit, PEqualNP.Outside.L_meta_53961.gates_ok, by decide, ?_⟩
  decide +kernel
