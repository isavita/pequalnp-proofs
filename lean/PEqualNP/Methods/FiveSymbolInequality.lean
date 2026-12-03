import PEqualNP.Library.AmortizedRectangleCover

/-!
# The five-symbol inequality table

The support is the edge set of the bipartite crown graph with five vertices
on each side. Two-element row sets and their complements give ten rectangles.
-/

namespace PEqualNP.FiveSymbolInequality

open PEqualNP.TensorRectangleCertificate Filter
open scoped Topology

def unequal (x y : Fin 5) := decide (x ≠ y)

private def pairMask : Fin 10 → ℕ := ![3, 5, 9, 17, 6, 10, 18, 12, 20, 24]
private def rowSet (j : Fin 10) := Finset.univ.filter fun x : Fin 5 => (pairMask j).testBit x
private def colSet (j : Fin 10) := (rowSet j)ᶜ

private def multi : MultiCover unequal 10 3 where
  left := rowSet
  right := colSet
  inside := by decide +kernel
  often := by decide +kernel

private def markedRow : Fin 20 → Fin 5 := ![0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4]
private def markedCol : Fin 20 → Fin 5 := ![1,2,3,4,0,2,3,4,0,1,3,4,0,1,2,4,0,1,2,3]

private def pack : RectanglePacking unequal 20 6 where
  row := markedRow
  col := markedCol
  accepted := by decide +kernel
  bounded := by decide +kernel

private def code : Fin 5 → ℕ := ![3,5,6,9,10]

private lemma four_rectangles : HasCoverNumber unequal 4 := by
  constructor
  · refine ⟨fun j => {x | (code x).testBit j = true}, fun j => {y | (code y).testBit j = false}, ?_⟩
    unfold Covers
    decide +kernel
  · intro k L R h
    have f := (fractionalProduct_bounds (fun _ : Fin 1 => unequal) (fun _ => 20) (fun _ => 6)
      (fun _ => 10) (fun _ => 3) (fun _ => pack) (fun _ => multi)).1
    have lift : Covers (tableProduct (fun _ : Fin 1 => unequal))
        (fun j => {x | x 0 ∈ L j}) (fun j => {y | y 0 ∈ R j}) := by
      intro x y
      simpa [tableProduct, Fin.forall_fin_one] using h (x 0) (y 0)
    have bound : 20 ≤ k*6 := by simpa using f k _ _ lift
    omega

/-- Accepted cells indexed by distinct labels must have at least one rejected
crossed cell for each pair of different labels. -/
def IsFoolingSet {q : ℕ} (row col : Fin q → Fin 5) : Prop :=
  (∀ i, row i ≠ col i) ∧
  ∀ i j, row i ≠ col j → row j ≠ col i → i = j

private lemma fooling_bound {q : ℕ} {row col : Fin q → Fin 5} (h : IsFoolingSet row col) : q ≤ 3 := by
  by_cases hq : 0 < q
  · let root : Fin q := ⟨0,hq⟩
    have rows : Function.Injective row := by
      intro i j eq
      exact h.2 i j (by simpa only [eq] using h.1 j) (by simpa only [← eq] using h.1 i)
    have cols : Function.Injective col := by
      intro i j eq
      exact h.2 i j (by simpa only [← eq] using h.1 i) (by simpa only [eq] using h.1 j)
    have other (i : Fin q) (hi : i ≠ root) (hr : row i ≠ col root) : col i = row root := by
      by_contra bad
      exact hi (h.2 i root hr (Ne.symm bad))
    let tag (i : Fin q) : Fin 3 := if i = root then 0 else if row i = col root then 1 else 2
    have inj : Function.Injective tag := by
      intro i j eq
      by_cases hi : i = root <;> by_cases hj : j = root
      · exact hi.trans hj.symm
      · by_cases pj : row j = col root <;> simp [tag, hi, hj, pj] at eq
      · by_cases pi : row i = col root <;> simp [tag, hi, hj, pi] at eq
      · by_cases pi : row i = col root <;> by_cases pj : row j = col root
        · exact rows (pi.trans pj.symm)
        · simp [tag, hi, hj, pi, pj] at eq
        · simp [tag, hi, hj, pi, pj] at eq
        · exact cols ((other i hi pi).trans (other j hj pj).symm)
    simpa using Fintype.card_le_of_injective tag inj
  · omega

/-- One copy needs four rectangles and has a largest fooling set of size three. Each copy in a long independent block
costs exactly `log₂ (10 / 3)` bits in the limit. The finite bounds hold also
for the empty block. -/
theorem fiveSymbol_coverPrice :
    HasCoverNumber unequal 4 ∧
    ((∃ (row col : Fin 3 → Fin 5), IsFoolingSet row col) ∧
      ∀ k (row col : Fin k → Fin 5), IsFoolingSet row col → k ≤ 3) ∧
    let count := fun n : ℕ => rectangleCoverNumber (tableProduct (fun _ : Fin n => unequal))
    (∀ n : ℕ, ((10:ℝ)/3)^n ≤ (count n : ℝ) ∧ count n ≤ (10^n / 3^n+1)*(20*n+1)) ∧
    Tendsto (fun n : ℕ => Real.logb 2 (count n) / (n : ℝ)) atTop (𝓝 (Real.logb 2 ((10:ℝ)/3))) := by
  have cells : acceptedCount unequal = 20 := by decide +kernel
  have rates := amortizedCoverPrice unequal multi pack (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨four_rectangles, ⟨⟨![0,1,2], ![1,2,0], ?_⟩, fun _ _ _ h => fooling_bound h⟩, ?_⟩
  · unfold IsFoolingSet
    decide +kernel
  · simpa only [cells, Nat.cast_ofNat] using rates

end PEqualNP.FiveSymbolInequality
