import ConditionalFourteen

namespace SixInput128114.Frontier

open SynthesisBounds PEqualNP.MetaComplexity

/-- Bit i selects truth-table row i. Each mask omits one quadrant of two input bits. -/
def restrictions : List Nat := [
  0xfffffffff0f0f0f0,
  0xffffffffcccccccc,
  0xaaaaffffaaaaffff,
  0xffff00ffffff00ff,
  0xdddddddddddddddd,
  0xff55ff55ff55ff55,
  0xff33ff33ff33ff33,
  0xffff0000ffffffff,
  0xffffffff33333333,
  0xff00ff00ffffffff,
  0x55555555ffffffff,
  0xfcfcfcfcfcfcfcfc,
  0xfafafafafafafafa,
  0xfff0fff0fff0fff0,
  0xfffff0f0fffff0f0]

private def quadrantMasks : List Nat := do
  let i ← List.range 6
  let j ← List.range 6
  guard (i < j)
  let a ← [varTabs.getD i 0, full64 ^^^ varTabs.getD i 0]
  let b ← [varTabs.getD j 0, full64 ^^^ varTabs.getD j 0]
  return full64 ^^^ (a &&& b)

/-- There are fifteen distinct restrictions, each retaining 48 of the 64 inputs. -/
theorem rows_checked :
    restrictions.Nodup ∧ restrictions.length = 15 ∧
    restrictions.all quadrantMasks.contains = true ∧
    restrictions.all (fun r => ((List.range 64).filter (fun i => r.testBit i)).length == 48) = true := by
  decide +kernel

/-- If each specified restriction needs eleven binary gates even with free complements,
then the original AND/OR/NOT circuit has minimum size fourteen. -/
theorem fourteen_of_row_bounds
    (bounds : ∀ r ∈ restrictions, LowU true r target 11) :
    HasCircuitSize 6 (fun x => (12604639589583310928 : ℕ).testBit (tableIndex x)) 14 ∧
      ∀ k, HasCircuitSize 6 (fun x => (12604639589583310928 : ℕ).testBit (tableIndex x)) k → 14 ≤ k := by
  apply Remaining.exact_of_restrictions
  refine ⟨bounds 0xfffffffff0f0f0f0 (by decide +kernel), ?_⟩
  refine ⟨bounds 0xffffffffcccccccc (by decide +kernel), ?_⟩
  refine ⟨bounds 0xaaaaffffaaaaffff (by decide +kernel), ?_⟩
  refine ⟨bounds 0xffff00ffffff00ff (by decide +kernel), ?_⟩
  refine ⟨bounds 0xdddddddddddddddd (by decide +kernel), ?_⟩
  refine ⟨bounds 0xff55ff55ff55ff55 (by decide +kernel), ?_⟩
  refine ⟨bounds 0xff33ff33ff33ff33 (by decide +kernel), ?_⟩
  refine ⟨bounds 0xffff0000ffffffff (by decide +kernel), ?_⟩
  refine ⟨bounds 0xffffffff33333333 (by decide +kernel), ?_⟩
  refine ⟨bounds 0xff00ff00ffffffff (by decide +kernel), ?_⟩
  refine ⟨bounds 0x55555555ffffffff (by decide +kernel), ?_⟩
  refine ⟨bounds 0xfcfcfcfcfcfcfcfc (by decide +kernel), ?_⟩
  refine ⟨bounds 0xfafafafafafafafa (by decide +kernel), ?_⟩
  refine ⟨bounds 0xfff0fff0fff0fff0 (by decide +kernel), ?_⟩
  refine ⟨bounds 0xfffff0f0fffff0f0 (by decide +kernel), ?_⟩
  exact True.intro

#print axioms rows_checked
#print axioms fourteen_of_row_bounds

end SixInput128114.Frontier
