import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54507

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨.or, [0, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [5, 17]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [4, 20]⟩], 21⟩

theorem monotone : Monotone2 circuit := by
  intro g hg
  simp only [circuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

end PEqualNP.Outside.L_meta_54507

theorem PEqualNP.Outside.L_meta_54507 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (851325 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  refine ⟨PEqualNP.Outside.L_meta_54507.circuit, PEqualNP.Outside.L_meta_54507.monotone, by decide, ?_⟩
  decide +kernel
