import PEqualNP.Library.SixBySixCircuitSearch

/-! Transfer a lower bound on observed cells to every completion of the table. -/

namespace PEqualNP.SixBySixCircuitSearch

open PEqualNP.Outside.V_meta_124111__k15_aux (FULL)

/-- A row-major table whose selected cells have the prescribed values. -/
abbrev Completion (bits mask : ℕ) :=
  {A : Fin 36 → Bool // ∀ i : Fin 36, mask.testBit i = true → A i = bits.testBit i}

/-- A cell on which a completion may choose either value. -/
abbrev FreeCell (mask : ℕ) := {i : Fin 36 // mask.testBit i = false}

/-- Restricting a completion to its free cells records all its independent choices. -/
def completionEquiv (bits mask : ℕ) : Completion bits mask ≃ (FreeCell mask → Bool) where
  toFun A i := A.val i.val
  invFun g := ⟨fun i => if h : mask.testBit i = false then g ⟨i,h⟩ else bits.testBit i, by
    intro i hi
    simp [hi]⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    dsimp
    split
    · rfl
    · exact (A.property i (by cases h : mask.testBit i <;> simp_all)).symm
  right_inv g := by
    funext i
    dsimp
    split
    · rfl
    · rename_i h
      exact (h i.property).elim

theorem count_completions (bits mask : ℕ) :
    Fintype.card (Completion bits mask) = 2 ^ Fintype.card (FreeCell mask) := by
  rw [Fintype.card_congr (completionEquiv bits mask), Fintype.card_fun, Fintype.card_bool]

/-- Extend an exclusion certificate from some of the cells to a larger set of cells. -/
theorem grow_certificate {bits small large k : ℕ} (subset : small &&& large = small)
    (cert : Imp (T := bits) small k) : Imp (T := bits) large k := by
  have restrict : (bits &&& large) &&& small = bits &&& small := by
    rw [Nat.and_assoc, Nat.and_comm large small, subset]
  apply imp_inherit subset
  · intro zero
    apply cert.1
    rw [← restrict, zero, Nat.zero_and]
  · intro full
    apply cert.2.1
    rw [← restrict, full, Nat.and_comm large small, subset]
  · exact cert

/-- Any table with the same masked bits inherits the exclusion. -/
theorem transfer_certificate {bits other mask k : ℕ} (same : other &&& mask = bits &&& mask)
    (cert : Imp (T := bits) mask k) : Imp (T := other) mask k := by
  simpa only [Imp, same] using cert

private def tableWord (A : Fin 36 → Bool) : ℕ := (BitVec.ofBoolListLE (List.ofFn A)).toNat

private theorem tableWord_bit (A : Fin 36 → Bool) (i : Fin 36) :
    (tableWord A).testBit i = A i := by
  change (BitVec.ofBoolListLE (List.ofFn A)).getLsbD i = A i
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

private theorem mask_full {word : ℕ} (domain : word < 2 ^ 36) : word &&& FULL = word := by
  change word &&& (2 ^ 36 - 1) = word
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt domain]

/-- Index of a cell in the desk's row-major 36-bit encoding. -/
def cell (i j : Fin 6) : Fin 36 := ⟨6*i.val+j.val,by omega⟩

/-- A lower bound certified on a partial table holds for every circuit computing a completion. -/
theorem completion_lower_bound {bits mask budget : ℕ} (domain : mask < 2 ^ 36)
    (cert : Imp (T := bits) mask (budget+1)) (A : Completion bits mask)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (mono : PEqualNP.MetaComplexity.Monotone2 C)
    (rep : PEqualNP.Represents.Represents (fun i j : Fin 6 => A.val (cell i j)) C) :
    budget+1 ≤ C.size := by
  have fits : tableWord A.val < 2 ^ 36 := by
    simpa [tableWord] using (BitVec.ofBoolListLE (List.ofFn A.val)).isLt
  have agrees : tableWord A.val &&& mask = bits &&& mask := by
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and, Nat.testBit_and]
    cases selected : mask.testBit n with
    | false => simp
    | true =>
      have hn : n < 36 := by
        by_contra! ge
        have h := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le domain (Nat.pow_le_pow_right (by decide) ge))
        simp_all
      have val := (tableWord_bit A.val ⟨n,hn⟩).trans (A.property ⟨n,hn⟩ selected)
      simpa using val
  have cert' := grow_certificate (mask_full domain) (transfer_certificate agrees cert)
  apply circuit_lower_bound (tableWord A.val) budget (mask_full fits) cert' C mono
  intro i j
  exact (rep i j).trans (tableWord_bit A.val (cell i j)).symm

#print axioms count_completions
#print axioms completion_lower_bound

end PEqualNP.SixBySixCircuitSearch
