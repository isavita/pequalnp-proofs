import PEqualNP.Library.TensorUnitMinorRank

namespace PEqualNP.OneHotMatrix5577210073
open TensorRectangleCertificate

def signedTable (negative : Bool) (i j : Fin 6) : Bool :=
  let t := Nat.testBit 5577210073 (6*i.val+j.val)
  if negative then !t else t

private def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1)^j.val * A 0 j *
      laplace n (A.submatrix Fin.succ j.succAbove)

private theorem laplace_det (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : laplace n A = A.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih => simp only [laplace, Matrix.det_succ_row_zero, ih]

private def someRows (b : Bool) : Fin 5 → Fin 6 :=
  if b then ![1,2,3,4,5] else ![0,1,3,4,5]

private def someCols : Fin 5 → Fin 6 := ![1,2,3,4,5]

private theorem det_value (b : Bool) : (incidence ℤ (signedTable b)).det = if b then -2 else 2 := by
  rw [← laplace_det]
  cases b <;> decide +kernel

private theorem minor_value (b : Bool) :
    ((incidence ℤ (signedTable b)).submatrix (someRows b) someCols).det = -1 := by
  rw [← laplace_det]
  cases b <;> decide +kernel

private def rectangles5 : RectangleCertificate (signedTable false) 5 where
  left j := { i | ((![2,9,12,16,36] : Fin 5 → ℕ) j).testBit i.val }
  right j := { i | ((![35,25,19,12,5] : Fin 5 → ℕ) j).testBit i.val }
  cover := by unfold Covers; decide +kernel
  row := ![0,1,2,4,5]
  col := ![0,5,1,3,2]
  marked := by decide +kernel
  separate := by decide +kernel

private def rectangles6 : RectangleCertificate (signedTable true) 6 where
  left j := { i | ((![1,2,9,16,32,36] : Fin 6 → ℕ) j).testBit i.val }
  right j := { i | ((![38,28,36,51,58,40] : Fin 6 → ℕ) j).testBit i.val }
  cover := by unfold Covers; decide +kernel
  row := ![0,1,2,3,4,5]
  col := ![1,2,3,5,0,4]
  marked := by decide +kernel
  separate := by decide +kernel

/-- Independent signed copies have the same rank base for either sign. The
optimal number of rectangles distinguishes the two signs. -/
theorem signed_product_rank_and_cover (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I]
    (negative : I → Bool) :
    (incidence K (tableProduct (fun i => signedTable (negative i)))).rank =
      (if ringChar K = 2 then 5 else 6)^Fintype.card I ∧
    HasCoverNumber (tableProduct (fun i => signedTable (negative i)))
      (∏ i, if negative i then 6 else 5) := by
  constructor
  · have hd : ((ringChar K : ℤ) ∣ 2) ↔ ringChar K = 2 := by
      constructor
      · intro yes
        apply CharP.ringChar_of_prime_eq_zero Nat.prime_two
        simpa using (CharP.intCast_eq_zero_iff K (ringChar K) 2).mpr yes
      · intro eq
        simp [eq]
    have value (i : I) : ((ringChar K : ℤ) ∣ (if negative i then (-2 : ℤ) else 2)) ↔ ringChar K = 2 := by
      cases negative i <;> simpa using hd
    rw [product_rank_of_unit_minors K (fun _ => 5) (fun i => signedTable (negative i))
      (fun i => someRows (negative i)) (fun _ => someCols) (fun i => if negative i then -2 else 2)
      (fun i => det_value (negative i)) (fun i => Or.inr (minor_value (negative i)))]
    simp_rw [value]
    simp
  · apply (tensorProduct_certificates K (fun i => signedTable (negative i))).2
    intro i
    cases negative i
    · exact rectangles5
    · exact rectangles6

#print axioms signed_product_rank_and_cover
end PEqualNP.OneHotMatrix5577210073
