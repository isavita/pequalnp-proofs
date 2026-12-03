import PEqualNP.Outside.V_meta_124744__k14

namespace MonotoneMatrix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma fanIn {C : Circuit} (h : Monotone2 C) : FanInTwo C := by
  intro g hg
  obtain ⟨op, inputs⟩ := h g hg
  refine ⟨?_, inputs⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
  exact op.elim Or.inl (fun e => Or.inr (Or.inl e))

lemma noNegations {C : Circuit} (h : Monotone2 C) : PEqualNP.NotBracket.notCount C = 0 := by
  classical
  simp [PEqualNP.NotBracket.notCount]
  intro g hg
  have op := (h g hg).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
  rcases op with eq | eq <;> simp [eq]

def witness18 : Circuit :=
  ⟨[
    ⟨.or, [6, 10]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.and, [15, 20]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.and, [3, 19]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.or, [21, 25]⟩,
    ⟨.or, [26, 24]⟩,
    ⟨.or, [27, 22]⟩,
    ⟨.or, [28, 23]⟩], 29⟩

theorem upper18 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6 * i.val + j.val)) C := by
  refine ⟨witness18, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, witness18]
  · unfold NestedCover.ReadsBack
    decide +kernel
  · decide +kernel

theorem fourteen_le (C : Circuit) (h : Monotone2 C) (back : NestedCover.ReadsBack 12 C)
    (rep : PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 4344976887 (6 * i.val + j.val)) C) :
    14 ≤ C.size := by
  apply PEqualNP.Outside.V_meta_124744__k14.2 C (fanIn h) back _ rep
  rw [noNegations h]
  decide

/-- The ordinary six-row, six-column monotone one-hot circuit has size between 14 and 18. -/
theorem checked_bounds :
    (∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C) ∧
    (∀ C : Circuit, Monotone2 C → NestedCover.ReadsBack 12 C →
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C →
      14 ≤ C.size) := ⟨upper18,fourteen_le⟩

#print axioms checked_bounds
end MonotoneMatrix
