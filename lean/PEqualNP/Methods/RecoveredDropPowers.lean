import PEqualNP.Methods.RecoveredDrops
import PEqualNP.Methods.TensorNotCount

/-! Recovered drops count inversions in conjunctions of independent blocks
of ordinary Boolean inputs. The six-bit desk table has exactly two
recoverable drops per block. -/

namespace PEqualNP.Methods.RecoveredDropPowers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Methods.RecoveredDrops PEqualNP.Methods.TensorNotCount

/-- Each recovered drop in each factor contributes to Markov's inversion bound. -/
theorem power_not {n d t : ℕ} {f : (Fin n → Bool) → Bool} {a b : Fin n → Bool}
    (chain : Returns f d a b) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t*d+1 ≤ 2 ^ notCount C := by
  let encode (x : Fin t → Fin n → Bool) (w : Fin (t*n)) :=
    x (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  exact not_count (returns_power chain t) encode
    (fun _ _ h w => h (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2) C legal computes

/-- Counts of essential inputs and necessary inversions contribute separately to total size. -/
theorem power_size {n d t : ℕ} {f : (Fin n → Bool) → Bool} {a b : Fin n → Bool}
    (chain : Returns f d a b) (essential : AllEssential f) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin n → Bool, C.eval (input blocks) = tensorAnd f blocks) :
    t*n + Nat.clog 2 (t*d+1) ≤ C.size+1 := by
  have wires := tensor_support_not_bound f a chain.first essential C legal computes
  have inversions := Nat.clog_le_of_le_pow (power_not chain C legal computes)
  omega

/-- The six-input desk table with its ordinary binary encoding. -/
def table (x : Fin 6 → Bool) : Bool := (12604639589583310928 : ℕ).testBit (tableIndex x)

private def row (r : ℕ) (i : Fin 6) : Bool := r.testBit i.val

private theorem two_returns : Returns table 2 (row 4) (row 63) :=
  .step (.step (.base (le_refl _) (by decide) (by decide))
    (show row 4 ≤ row 36 by decide) (show row 36 ≤ row 38 by decide) (by decide) (by decide))
    (show row 38 ≤ row 46 by decide) (show row 46 ≤ row 63 by decide) (by decide) (by decide)

private def support {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = true

private theorem weight_strict {n : ℕ} : StrictMono (fun x : Fin n → Bool => (support x).card) := by
  intro x y h
  have sub : support x ⊆ support y := by
    intro i hi
    simpa [support] using (Bool.le_iff_imp.mp (h.le i) (by simpa [support] using hi))
  have different : support x ≠ support y := by
    intro eq
    apply h.ne
    funext i
    apply Bool.eq_iff_iff.mpr
    have mem : i ∈ support x ↔ i ∈ support y := by rw [eq]
    simpa [support] using mem
  exact Finset.card_lt_card (lt_of_le_of_ne sub different)

/-- Each recovered drop on a Boolean cube uses two strict increases in Hamming weight. -/
theorem twice_returns_le_arity {n k : ℕ} {f : (Fin n → Bool) → Bool} {x y}
    (h : Returns f k x y) : 2*k ≤ n := by
  have span := rank_bound h _ weight_strict
  have bound : (support y).card ≤ n := by simpa using Finset.card_le_univ (support y)
  omega

private theorem most_two {d : ℕ} {x y : Fin 6 → Bool} (h : Returns table d x y) : d ≤ 2 := by
  have nonzero : ∀ v : Fin 6 → Bool, table v = true → 0 < (support v).card := by decide +kernel
  have upper : (support y).card ≤ 6 := by simpa using Finset.card_le_univ (support y)
  have lower := nonzero x h.first
  have span := rank_bound h _ weight_strict
  omega

/-- For every number of copies, the maximum number of recovered drops on an
increasing input chain is exactly twice the number of copies. -/
theorem six_bit_greatest (t : ℕ) :
    IsGreatest {d : ℕ | ∃ a b : Fin t → Fin 6 → Bool, Returns (allCopies table) d a b} (t*2) :=
  greatest_power ⟨⟨_,_,two_returns⟩,fun _ ⟨_,_,h⟩ => most_two h⟩ t

private def yesRow : Fin 6 → ℕ := ![4,34,4,20,12,4]
private def noRow : Fin 6 → ℕ := ![5,32,0,28,28,36]

private theorem table_essential : AllEssential table := by
  have cert : ∀ j : Fin 6, table (row (yesRow j)) = true ∧ table (row (noRow j)) = false ∧
      ∀ i, i ≠ j → row (yesRow j) i = row (noRow j) i := by decide +kernel
  exact fun j => ⟨_,_,cert j⟩

/-- Inversion and total-size lower bounds for the conjunction of any number
of copies of the six-bit table. -/
theorem six_bit_bounds {t : ℕ} (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin t → Fin 6 → Bool, C.eval (input blocks) = tensorAnd table blocks) :
    t*2+1 ≤ 2 ^ notCount C ∧ t*6 + Nat.clog 2 (t*2+1) ≤ C.size+1 :=
  ⟨power_not two_returns C legal computes, power_size two_returns table_essential C legal computes⟩

/-- Two copies require at least three NOT gates and at least fourteen total gates. -/
theorem two_copy_bounds (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ blocks : Fin 2 → Fin 6 → Bool, C.eval (input blocks) = tensorAnd table blocks) :
    3 ≤ notCount C ∧ 14 ≤ C.size := by
  obtain ⟨notBound,sizeBound⟩ := six_bit_bounds C legal computes
  have inv := Nat.clog_le_of_le_pow notBound
  have rounded : Nat.clog 2 (2*2+1) = 3 := by decide
  omega

end PEqualNP.Methods.RecoveredDropPowers
