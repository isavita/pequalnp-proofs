import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15
def swapCells (p q w : ℕ) : ℕ :=
  if w.testBit p = w.testBit q then w else (w ^^^ (2 ^ p)) ^^^ (2 ^ q)

lemma testBit_swapCells (p q w i : ℕ) :
    (swapCells p q w).testBit i = w.testBit (Equiv.swap p q i) := by
  by_cases hp : i = p <;> by_cases hq : i = q
  · subst p; subst q; simp [swapCells]
  · subst i
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hq]
  · subst i
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hp]
  · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
    by_cases h : w.testBit p = w.testBit q <;>
      simp [swapCells, h, Nat.testBit_xor, Ne.symm hp, Ne.symm hq]

lemma swapCells_involutive (p q : ℕ) : Function.Involutive (swapCells p q) := by
  intro w
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapCells, Equiv.swap_apply_self]

def reindexCells : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (p,q) :: rest, w => reindexCells rest (swapCells p q w)

lemma reindexCells_injective (π : List (ℕ × ℕ)) : Function.Injective (reindexCells π) := by
  induction π with
  | nil => exact fun _ _ h => h
  | cons pq rest ih =>
    exact ih.comp (swapCells_involutive pq.1 pq.2).injective

lemma reindexCells_zero (π : List (ℕ × ℕ)) : reindexCells π 0 = 0 := by
  induction π with
  | nil => rfl
  | cons pq rest ih => simpa [reindexCells, swapCells] using ih

lemma reindexCells_and (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x &&& y) = reindexCells π x &&& reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x &&& y) = swapCells pq.1 pq.2 x &&& swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_or (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ||| y) = reindexCells π x ||| reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ||| y) = swapCells pq.1 pq.2 x ||| swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_xor (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ^^^ y) = reindexCells π x ^^^ reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ^^^ y) = swapCells pq.1 pq.2 x ^^^ swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma build_reindex {M goal k nu : ℕ} {av : Finset ℕ}
    (h : build (bopM M) (uopM M) goal k nu av) (π : List (ℕ × ℕ)) :
    build (bopM (reindexCells π M)) (uopM (reindexCells π M)) (reindexCells π goal)
      k nu (av.image (reindexCells π)) := by
  have inj := reindexCells_injective π
  induction k generalizing av nu with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, ab, z, hz, tail⟩ | ⟨n, hn, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
        fun he => ab (inj he), _, ?_, htail⟩)
      simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1.elim (fun e => Or.inl (e ▸ reindexCells_and π a b))
        (fun e => Or.inr (e ▸ reindexCells_or π a b)), ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inr ⟨n, hn, _, Finset.mem_image_of_mem _ ha, _, ?_, htail⟩)
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1 ▸ reindexCells_xor π M a, ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))

theorem transfer_floor {A B k nu : ℕ} {raw raws : List ℕ} (π : List (ℕ × ℕ))
    (area : reindexCells π A = B)
    (target : reindexCells π (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (inputs : (localInputs raw A).image (reindexCells π) ⊆ localInputs raws B)
    (verified : localRefute raws B k nu) : localRefute raw A k nu := by
  intro run
  have moved := build_reindex run π
  rw [area, target] at moved
  exact verified (build_subset moved inputs)

end PEqualNP.Outside.V_meta_124687__k15
