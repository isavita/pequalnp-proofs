import PEqualNP.Library.MonotoneInputCertificate
import SignedTensor5577210073

/-!
# OR gates for table 5577210073 and its independent powers

At the rejected cell (0,2), eight accepted cells change disjoint sets of the
eligible input wires. For products, each signed factor has an accepted perfect
matching. The theorem allows the rows and columns to be enumerated in any order.
-/

namespace PEqualNP.OneHotMatrix5577210073
open CircuitLowerBounds MetaComplexity MonotoneRectangleBound MonotoneInputCertificate TensorRectangleCertificate

private def cells : Fin 8 → Fin 6 × Fin 6 :=
  ![(0,0),(0,3),(0,4),(2,2),(4,2),(5,2),(1,5),(3,1)]

private def input (p : Fin 6 × Fin 6) := Represents.oneEach p.1 p.2

/-- Eight disjoint changes at (0,2) force seven OR gates, with arbitrary AND gates. -/
theorem seven_or_gates (C : Circuit) (hm : Monotone2 C) (rep : Represents.Represents (signedTable false) C) :
    7 ≤ gateCount true C := by
  have yes : ∀ i, signedTable false (cells i).1 (cells i).2 = true := by decide +kernel
  have fixed : C.eval (input (0,2)) = false := (rep 0 2).trans (by decide +kernel)
  have small : ∀ (k : Fin 12), (input (0,2)).getD k.val false = false → ∀ i j,
      (input (cells i)).getD k.val false ≠ false → (input (cells j)).getD k.val false ≠ false → i = j := by decide +kernel
  have bound := disjoint_samples C hm input 12 (fun p => by simp [input,Represents.oneEach])
    (0,2) false fixed cells (fun i => by rw [show C.eval (input (cells i)) = true from (rep _ _).trans (yes i)]; decide)
    (fun k ok i j h1 h2 => by
      by_cases hk : k < 12
      · exact small ⟨k,hk⟩ ok i j h1 h2
      · have len : (input (cells i)).length = 12 := by simp [input,Represents.oneEach]
        exact False.elim (h1 (List.getD_eq_default _ _ (len ▸ Nat.le_of_not_gt hk))))
  change 8 ≤ gateCount true C + 1 at bound
  omega

private def matching (negative : Bool) : Fin 6 → Fin 6 :=
  if negative then ![1,2,3,5,0,4] else ![0,5,1,4,3,2]

/-- Every nonempty signed product of t copies needs at least 6^t minus one OR gates. -/
theorem signed_product_or_gates {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (negative : I → Bool)
    {n m : Nat} (rows : Fin n ≃ (I → Fin 6)) (cols : Fin m ≃ (I → Fin 6)) (C : Circuit) (hm : Monotone2 C)
    (rep : Represents.Represents (fun x y => tableProduct (fun i => signedTable (negative i)) (rows x) (cols y)) C) :
    6 ^ Fintype.card I ≤ gateCount true C + 1 := by
  classical
  have perms (b : Bool) : Function.Injective (matching b) := by
    unfold Function.Injective
    cases b <;> decide +kernel
  have yes (b : Bool) : ∀ j, signedTable b j (matching b j) = true := by cases b <;> decide +kernel
  let x (_ : I) : Fin 6 := 0
  let y (i : I) : Fin 6 := if negative i then 0 else 2
  obtain ⟨i⟩ := ‹Nonempty I›
  have no : signedTable (negative i) (x i) (y i) = false := by
    cases h : negative i <;> simpa [x,y,h] using
      (show signedTable _ 0 _ = false by decide +kernel)
  simpa using tensor_matching_or_bound (fun i => signedTable (negative i)) (fun _ j => j)
    (fun i => matching (negative i)) (fun _ => Function.injective_id) (fun i => perms (negative i))
    (fun i => yes (negative i)) x y ⟨i,no⟩ rows cols C hm rep

#print axioms seven_or_gates
#print axioms signed_product_or_gates
end PEqualNP.OneHotMatrix5577210073
