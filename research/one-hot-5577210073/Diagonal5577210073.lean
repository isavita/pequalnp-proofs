import PEqualNP.Library.MonotoneTensorDiagonal
import SignedTensor5577210073

namespace PEqualNP.OneHotMatrix5577210073
open MonotoneTensorSlices MonotoneTensorDiagonal
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound
open Finset

private def chosenColumn (negative : Bool) : Fin 6 → Fin 6 :=
  if negative then ![1,2,3,5,0,4] else ![0,5,1,4,3,2]

/-- Each sign of the table supports a tensor that restricts to six copies of
the field unit, including in characteristic two. -/
theorem signed_diagonal_six (K : Type*) [Field K] (negative : Bool) :
    ∃ T : (Bool → Fin 6) → K, (∀ x, T x ≠ 0 → signedTable negative (x false) (x true) = true) ∧
      ∃ L : Bool → Fin 6 → Fin 6 → K, localMap L T = diagonal (fun _ : Fin 6 => (1 : K)) := by
  let sample (j : Fin 6) (side : Bool) := if side then chosenColumn negative j else j
  have yes (j : Fin 6) : signedTable negative (sample j false) (sample j true) = true := by
    have known : ∀ b i, signedTable b i (chosenColumn b i) = true := by decide +kernel
    exact known negative j
  have distinct (side : Bool) : Function.Injective (fun j => sample j side) := by
    cases side with
    | false => exact fun _ _ h => h
    | true =>
      have perm : ∀ b, ∀ i j, chosenColumn b i = chosenColumn b j → i = j := by decide +kernel
      exact fun i j h => perm negative i j h
  exact diagonal_of_matching (K := K) (fun x => signedTable negative (x false) (x true)) sample yes distinct (fun _ => (1 : K))

/-- An arbitrary finite product of positive and complemented copies supports
a tensor with a diagonal restriction of length six to the number of copies. -/
theorem signed_diagonal_products (K : Type*) [Field K] {F : Type*} [Fintype F] [DecidableEq F]
    (negative : F → Bool) :
    ∃ T : (Bool → F → Fin 6) → K,
      (∀ x, T x ≠ 0 → ∀ f, signedTable (negative f) (x false f) (x true f) = true) ∧
      ∃ weight : Fin (6^Fintype.card F) → K, (∀ j, weight j ≠ 0) ∧
        ∃ L : Bool → Fin (6^Fintype.card F) → (F → Fin 6) → K, localMap L T = diagonal weight := by
  classical
  choose T supp L diag using fun f => signed_diagonal_six K (negative f)
  let joint (x : Bool → F → Fin 6) := ∏ f, T f (fun i => x i f)
  refine ⟨joint,?_,?_⟩
  · intro x nz f
    exact supp f _ (Finset.prod_ne_zero_iff.mp nz f (mem_univ f))
  · have product := product_diagonal_restriction (X := fun _ : F => fun _ : Bool => Fin 6)
      false (fun _ : F => 6) T (fun _ _ => (1 : K)) (fun _ _ => one_ne_zero) L diag
    have size : (∏ _ : F, (6 : Nat)) = 6^Fintype.card F := by simp
    rw [size] at product
    exact product

/-- A monotone circuit for a nonempty signed product needs at least six to
the number of copies minus one OR gates. Input labels may be repeated. -/
theorem signed_diagonal_or_bound (K : Type*) [Field K] {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    (negative : F → Bool) {w : Nat} (wire : Fin w → Sigma (fun _ : Bool => F → Fin 6))
    (C : Circuit) (mono : Monotone2 C)
    (rep : ∀ x, C.eval (siteInput wire x) =
      decide (∀ f, signedTable (negative f) (x false f) (x true f) = true)) :
    6^Fintype.card F ≤ gateCount true C + 1 := by
  let joint (x : Bool → F → Fin 6) := decide (∀ f, signedTable (negative f) (x false f) (x true f) = true)
  let anchor (i : Bool) (f : F) : Fin 6 := if i && !negative f then 1 else 0
  have off : joint anchor = false := by
    apply decide_eq_false
    intro all
    let f := Classical.choice (inferInstance : Nonempty F)
    have no : signedTable (negative f) (anchor false f) (anchor true f) = false := by
      cases h : negative f <;> simp [anchor,h] <;> decide +kernel
    exact Bool.false_ne_true (no.symm.trans (all f))
  obtain ⟨T,supp,weights,nz,L,eq⟩ := signed_diagonal_products K negative
  exact diagonal_restriction_or_bound wire joint T (fun x ne => decide_eq_true (supp x ne))
    anchor off C mono rep false true (by decide) weights nz L eq

#print axioms signed_diagonal_six
#print axioms signed_diagonal_products
#print axioms signed_diagonal_or_bound
end PEqualNP.OneHotMatrix5577210073
