import PEqualNP.Library.MonotoneProductInputs

namespace PEqualNP.OneHotMatrix4344976887
open PEqualNP.TensorRectangleCertificate PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped BigOperators

def signedTable (negative : Bool) (x y : Fin 6) : Bool :=
  let entry := Nat.testBit 4344976887 (6*x.val+y.val)
  if negative then !entry else entry

private def certificate5 : RectangleCertificate (signedTable false) 5 where
  left j := { i | ((![3,5,8,27,43] : Fin 5 → ℕ) j).testBit i.val }
  right j := { i | ((![23,49,62,2,4] : Fin 5 → ℕ) j).testBit i.val }
  cover := by unfold Covers; decide +kernel
  row := ![0,1,3,4,5]
  col := ![5,0,3,1,2]
  marked := by decide +kernel
  separate := by decide +kernel

private def certificate6 : RectangleCertificate (signedTable true) 6 where
  left j := { i | ((![4,16,32,50,55,56] : Fin 6 → ℕ) j).testBit i.val }
  right j := { i | ((![14,61,59,40,8,1] : Fin 6 → ℕ) j).testBit i.val }
  cover := by unfold Covers; decide +kernel
  row := ![0,1,2,3,4,5]
  col := ![3,5,1,0,2,4]
  marked := by decide +kernel
  separate := by decide +kernel

/-- Any finite product of ordinary and complemented factors has this exact cover number. -/
theorem mixed_cover_number {I : Type*} [Fintype I] [DecidableEq I] (negative : I → Bool) :
    HasCoverNumber (tableProduct (fun i => signedTable (negative i)))
      (∏ i, if negative i then 6 else 5) := by
  apply (tensorProduct_certificates ℚ (fun i => signedTable (negative i))).2
  intro i
  cases h : negative i
  · exact certificate5
  · exact certificate6

private lemma active_count (b : Bool) : (activeRows (signedTable b)).card = 6 := by
  cases b <;> decide +kernel

private lemma forced_count (b : Bool) : (forcedRows (signedTable b)).card = 6 := by
  cases b <;> decide +kernel

private lemma active_transpose (b : Bool) : (activeRows (fun x y => signedTable b y x)).card = 6 := by
  cases b <;> decide +kernel

private lemma forced_transpose (b : Bool) : (forcedRows (fun x y => signedTable b y x)).card = 6 := by
  cases b <;> decide +kernel

/-- With one input per row tuple and one per column tuple, all tuple wires are
forced for every positive number of copies. -/
theorem mixed_gate_bound {t n m : ℕ} (ht : 0 < t) (negative : Fin t → Bool)
    (rows : Fin n ≃ (Fin t → Fin 6)) (cols : Fin m ≃ (Fin t → Fin 6))
    (C : Circuit) (mono : Monotone2 C)
    (rep : PEqualNP.Represents.Represents
      (fun u v => tableProduct (fun i => signedTable (negative i)) (rows u) (cols v)) C) :
    2 * 6^t ≤ C.size + 1 := by
  have bound := monotone_product_gate_bound (fun i => signedTable (negative i)) rows cols C mono rep
  simpa [productForcedCount,active_count,forced_count,active_transpose,forced_transpose,
    Nat.zero_pow ht,two_mul] using bound

theorem one_of_each_cover :
    HasCoverNumber (tableProduct (fun b : Bool => signedTable b)) 30 := by
  have size : (∏ b : Bool, if b then 6 else 5) = (30 : ℕ) := by decide
  rw [← size]
  exact mixed_cover_number id

theorem two_copy_gate_bound (negative : Fin 2 → Bool)
    (rows cols : Fin 36 ≃ (Fin 2 → Fin 6)) (C : Circuit) (mono : Monotone2 C)
    (rep : PEqualNP.Represents.Represents
      (fun u v => tableProduct (fun i => signedTable (negative i)) (rows u) (cols v)) C) :
    71 ≤ C.size := by
  have h := mixed_gate_bound (t := 2) (by decide) negative rows cols C mono rep
  norm_num at h
  omega

end PEqualNP.OneHotMatrix4344976887
