import PEqualNP.Library.Matrix4344976887Products
import PEqualNP.Library.MonotoneSubmatrix
import MonotoneLower16

namespace PEqualNP.OneHotMatrix4344976887
open TensorRectangleCertificate CircuitLowerBounds MetaComplexity Represents

private lemma rowOne (b : Bool) : ∀ i, ∃ j, signedTable b i j = true := by cases b <;> decide +kernel
private lemma colOne (b : Bool) : ∀ j, ∃ i, signedTable b i j = true := by cases b <;> decide +kernel
private lemma rowZero : ∀ i, ∃ j, signedTable false i j = false := by decide +kernel
private lemma colZero : ∀ j, ∃ i, signedTable false i j = false := by decide +kernel

/-- Multiplication by any table with an accepted cell in each row and column
preserves the four gates beyond the number of input wires. -/
theorem matrix_factor_gate_bound {X Y : Type*} {n m : ℕ}
    (rows : Fin n ≃ Fin 6 × X) (cols : Fin m ≃ Fin 6 × Y) (B : X → Y → Bool)
    (rowActive : ∀ x, ∃ y, B x y = true) (colActive : ∀ y, ∃ x, B x y = true)
    (anchor : ∃ x y, B x y = true) (C : Circuit) (mono : Monotone2 C)
    (rep : Represents (fun u v => signedTable false (rows u).1 (cols v).1 && B (rows u).2 (cols v).2) C) :
    n + m + 4 ≤ C.size := by
  have single (s : ℕ) (h : RepSizeAtMost (signedTable false) s) : 16 ≤ s := by
    obtain ⟨D,hm,hs,hr⟩ := h
    exact (MonotoneMatrix.ExactSearch.lower_bound_16 D hm hr).trans hs
  have bound := product_factor_excess rows cols (signedTable false) B
    (rowOne false) rowZero (colOne false) colZero rowActive colActive
    ⟨0,0,by decide +kernel⟩ anchor single (s := C.size) ⟨C,mono,le_rfl,rep⟩
  omega

/-- An ordinary copy, followed by any number of ordinary or complemented copies. -/
theorem repeated_factor_gate_bound {t n m : ℕ} (negative : Fin t → Bool)
    (rows : Fin n ≃ Fin 6 × (Fin t → Fin 6)) (cols : Fin m ≃ Fin 6 × (Fin t → Fin 6))
    (C : Circuit) (mono : Monotone2 C) (rep : Represents (fun u v =>
      signedTable false (rows u).1 (cols v).1 && tableProduct (fun i => signedTable (negative i)) (rows u).2 (cols v).2) C) :
    2 * 6^(t+1) + 4 ≤ C.size := by
  let B := tableProduct (fun i => signedTable (negative i))
  have rowActive (x : Fin t → Fin 6) : ∃ y, B x y = true := by
    choose y hy using fun i => rowOne (negative i) (x i)
    refine ⟨y,?_⟩
    simpa only [B,tableProduct,decide_eq_true_eq] using hy
  have colActive (y : Fin t → Fin 6) : ∃ x, B x y = true := by
    choose x hx using fun i => colOne (negative i) (y i)
    refine ⟨x,?_⟩
    simpa only [B,tableProduct,decide_eq_true_eq] using hx
  obtain ⟨y,hy⟩ := rowActive (fun _ => 0)
  have bound := matrix_factor_gate_bound rows cols B rowActive colActive ⟨_,y,hy⟩ C mono rep
  have hn : n = 6 * 6^t := by simpa using Fintype.card_congr rows
  have hm : m = 6 * 6^t := by simpa using Fintype.card_congr cols
  rw [hn,hm] at bound
  rw [pow_succ]
  omega

/-- With one ordinary copy and one ordinary or complemented copy, the gate lower bound is 76. -/
theorem two_factor_gate_bound (negative : Bool) (rows cols : Fin 36 ≃ Fin 6 × Fin 6)
    (C : Circuit) (mono : Monotone2 C) (rep : Represents (fun u v =>
      signedTable false (rows u).1 (cols v).1 && signedTable negative (rows u).2 (cols v).2) C) :
    76 ≤ C.size := by
  obtain ⟨j,hj⟩ := rowOne negative 0
  exact matrix_factor_gate_bound rows cols (signedTable negative) (rowOne negative) (colOne negative)
    ⟨0,j,hj⟩ C mono rep

#print axioms matrix_factor_gate_bound
#print axioms repeated_factor_gate_bound
#print axioms two_factor_gate_bound
end PEqualNP.OneHotMatrix4344976887
