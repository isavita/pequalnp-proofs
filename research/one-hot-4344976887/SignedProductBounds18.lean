import PEqualNP.Library.Matrix4344976887Products
import PEqualNP.Library.MonotoneFactorTransfer
import PEqualNP.Outside.V_meta_124181__k18
import PEqualNP.Library.MonotoneReadsBack

namespace PEqualNP.OneHotMatrix4344976887
open TensorRectangleCertificate CircuitLowerBounds MetaComplexity Represents

private theorem ordinary_minimum {C : Circuit} (mono : Monotone2 C) (rep : Represents (signedTable false) C) :
    18 ≤ C.size := by
  obtain ⟨E, monoE, backE, sizeE, evalE⟩ := MonotoneNormalization.normalize 12 C mono
  have repE : Represents (signedTable false) E := fun i j =>
    (evalE _ (by simp [oneEach])).trans (rep i j)
  exact (Outside.V_meta_124181__k18.2 E monoE backE repE).trans sizeE.le

/-- The six-gate excess holds with an ordinary copy at any designated site;
the other factors may be ordinary or complemented independently. -/
theorem signed_product_gate_bound_18 {I : Type*} [Fintype I] [DecidableEq I]
    (negative : I → Bool) (j : I) (ordinary : negative j = false) {n m : ℕ}
    (rows : Fin n ≃ (I → Fin 6)) (cols : Fin m ≃ (I → Fin 6)) (C : Circuit) (mono : Monotone2 C)
    (rep : Represents (fun u v => tableProduct (fun i => signedTable (negative i)) (rows u) (cols v)) C) :
    2 * 6^Fintype.card I + 6 ≤ C.size := by
  have rp (i : I) : ∀ u, ∃ v, signedTable (negative i) u v = true := by
    cases h : negative i <;> decide +kernel
  have cp (i : I) : ∀ v, ∃ u, signedTable (negative i) u v = true := by
    cases h : negative i <;> decide +kernel
  have rz : ∀ u, ∃ v, signedTable (negative j) u v = false := by rw [ordinary]; decide +kernel
  have cz : ∀ v, ∃ u, signedTable (negative j) u v = false := by rw [ordinary]; decide +kernel
  have lower (s : ℕ) (h : RepSizeAtMost (signedTable (negative j)) s) : 18 ≤ s := by
    obtain ⟨D,hm,hs,repD⟩ := h
    rw [ordinary] at repD
    exact (ordinary_minimum hm repD).trans hs
  have bound := finite_product_factor_excess (fun i => signedTable (negative i)) j
    (Equiv.refl (Fin 6)) (Equiv.refl (Fin 6)) rows cols rp cp rz cz (fun _ => 0) lower
    (s := C.size) ⟨C,mono,le_rfl,rep⟩
  have hn : n = 6^Fintype.card I := by simpa using Fintype.card_congr rows
  have hm : m = 6^Fintype.card I := by simpa using Fintype.card_congr cols
  omega


private lemma rowOne (b : Bool) : ∀ i, ∃ j, signedTable b i j = true := by cases b <;> decide +kernel
private lemma colOne (b : Bool) : ∀ j, ∃ i, signedTable b i j = true := by cases b <;> decide +kernel
private lemma rowZero : ∀ i, ∃ j, signedTable false i j = false := by decide +kernel
private lemma colZero : ∀ j, ∃ i, signedTable false i j = false := by decide +kernel


private theorem matrix_factor_gate_bound_18 {X Y : Type*} {n m : ℕ}
    (rows : Fin n ≃ Fin 6 × X) (cols : Fin m ≃ Fin 6 × Y) (B : X → Y → Bool)
    (rowActive : ∀ x, ∃ y, B x y = true) (colActive : ∀ y, ∃ x, B x y = true)
    (anchor : ∃ x y, B x y = true) (C : Circuit) (mono : Monotone2 C)
    (rep : Represents (fun u v => signedTable false (rows u).1 (cols v).1 && B (rows u).2 (cols v).2) C) :
    n + m + 6 ≤ C.size := by
  have single (s : ℕ) (h : RepSizeAtMost (signedTable false) s) : 18 ≤ s := by
    obtain ⟨D,hm,hs,hr⟩ := h
    exact (ordinary_minimum hm hr).trans hs
  have bound := product_factor_excess rows cols (signedTable false) B
    (rowOne false) rowZero (colOne false) colZero rowActive colActive
    ⟨0,0,by decide +kernel⟩ anchor single (s := C.size) ⟨C,mono,le_rfl,rep⟩
  omega


theorem two_factor_gate_bound_78 (negative : Bool) (rows cols : Fin 36 ≃ Fin 6 × Fin 6)
    (C : Circuit) (mono : Monotone2 C) (rep : Represents (fun u v =>
      signedTable false (rows u).1 (cols v).1 && signedTable negative (rows u).2 (cols v).2) C) :
    78 ≤ C.size := by
  obtain ⟨j,hj⟩ := rowOne negative 0
  exact matrix_factor_gate_bound_18 rows cols (signedTable negative) (rowOne negative) (colOne negative)
    ⟨0,j,hj⟩ C mono rep

#print axioms two_factor_gate_bound_78
#print axioms signed_product_gate_bound_18
end PEqualNP.OneHotMatrix4344976887
