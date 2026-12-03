import PEqualNP.Library.ReadOncePairs

namespace PEqualNP.Methods.Circuit1876247781

open PEqualNP.ReadOncePairs

/-- The six promised entries at rows 0, 2 and 4 and columns 0, 1 and 4
exclude every read-once AND/OR formula, including formulas using only a
subset of the twelve row and column indicators. -/
theorem no_read_once :
    ¬ ∃ (s : Finset (Fin 6 ⊕ Fin 6)) (f : Formula (Fin 6 ⊕ Fin 6) s),
      ∀ i j : Fin 6, f.eval {Sum.inl i, Sum.inr j} =
        Nat.testBit 1876247781 (6 * i.val + j.val) := by
  apply oneHot_missingCorner (fun i j : Fin 6 => Nat.testBit 1876247781 (6 * i.val + j.val))
    Sum.inl Sum.inr (r := 0) (u := 4) (c := 0) (v := 1)
  · decide
  · decide
  · decide
  · decide
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩

end PEqualNP.Methods.Circuit1876247781
