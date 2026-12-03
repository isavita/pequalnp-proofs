import GridTiles
import GridReadOncePairs

namespace PEqualNP.Outside.V_meta_124687__k15

private def rowWord (i : Fin 6) : ℕ := 63 * 2 ^ (6 * i.val)
private def colWord (j : Fin 6) : ℕ := 0x41041041 * 2 ^ j.val

private theorem basis_pattern : ∀ w ∈ INP_ALL, ∀ i j : Fin 6,
    decide (w ∈ ({rowWord i, colWord j} : Finset ℕ)) =
      w.testBit (6 * i.val + j.val) := by decide +kernel

private theorem tree_formula {s : Finset ℕ} {z : ℕ} (tree : Tight.Tree (bopM CELL_FULL) s z)
    (raw : s ⊆ INP_ALL.toFinset) :
    ∃ f : PEqualNP.ReadOncePairs.Formula ℕ s, ∀ i j : Fin 6,
      f.eval {rowWord i, colWord j} = z.testBit (6 * i.val + j.val) := by
  induction tree with
  | leaf w =>
    exact ⟨.var w, fun i j => basis_pattern w (List.mem_toFinset.mp (raw (by simp))) i j⟩
  | @node l r x y v left right disjoint gate ihl ihr =>
    obtain ⟨f, hf⟩ := ihl (Finset.subset_union_left.trans raw)
    obtain ⟨g, hg⟩ := ihr (Finset.subset_union_right.trans raw)
    have ops := (Finset.mem_filter.mp gate).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ops
    rcases ops with rfl | rfl
    · refine ⟨.meet f g disjoint, ?_⟩
      intro i j
      simp only [PEqualNP.ReadOncePairs.Formula.eval, Nat.testBit_land, hf, hg]
    · refine ⟨.join f g disjoint, ?_⟩
      intro i j
      simp only [PEqualNP.ReadOncePairs.Formula.eval, Nat.testBit_lor, hf, hg]

theorem no_tight_initial_trace {s : Finset ℕ} {k nu : ℕ} {zs : List ℕ}
    (raw : s ⊆ INP_ALL.toFinset) (tight : s.card = k + 1) (length : zs.length ≤ k) :
    ¬ liveTrace (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL nu zs s := by
  intro trace
  have live := Tight.of_trace trace
  have small := Tight.live_card live
  have size : s.card = zs.length + 1 := by omega
  obtain ⟨f, hf⟩ := tree_formula (Tight.tree_of_live live size) raw
  have obstruction := PEqualNP.ReadOncePairs.oneHot_missingCorner
    (fun i j : Fin 6 => TARGET_FULL.testBit (6 * i.val + j.val)) rowWord colWord
    (r := 0) (u := 4) (c := 0) (v := 1) (by decide) (by decide) (by decide) (by decide)
    ⟨4, by decide⟩ ⟨2, by decide⟩
  exact obstruction ⟨s, f, hf⟩

end PEqualNP.Outside.V_meta_124687__k15

#print axioms PEqualNP.Outside.V_meta_124687__k15.no_tight_initial_trace
