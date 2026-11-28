import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55062

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [0, 1]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 11]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [12, 14]⟩], 15⟩

theorem gates_ok : FanInTwo circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_55062

theorem PEqualNP.Outside.L_meta_55062 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2165417 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_55062.circuit, PEqualNP.Outside.L_meta_55062.gates_ok, by decide, ?_⟩
  decide +kernel
