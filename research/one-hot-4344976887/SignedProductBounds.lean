import PEqualNP.Library.Matrix4344976887Products
import PEqualNP.Library.MonotoneFactorTransfer
import MonotoneLower16

namespace PEqualNP.OneHotMatrix4344976887
open TensorRectangleCertificate CircuitLowerBounds MetaComplexity Represents

/-- The four-gate excess holds with an ordinary copy at any designated site;
the other factors may be ordinary or complemented independently. -/
theorem signed_product_gate_bound {I : Type*} [Fintype I] [DecidableEq I]
    (negative : I → Bool) (j : I) (ordinary : negative j = false) {n m : ℕ}
    (rows : Fin n ≃ (I → Fin 6)) (cols : Fin m ≃ (I → Fin 6)) (C : Circuit) (mono : Monotone2 C)
    (rep : Represents (fun u v => tableProduct (fun i => signedTable (negative i)) (rows u) (cols v)) C) :
    2 * 6^Fintype.card I + 4 ≤ C.size := by
  have rp (i : I) : ∀ u, ∃ v, signedTable (negative i) u v = true := by
    cases h : negative i <;> decide +kernel
  have cp (i : I) : ∀ v, ∃ u, signedTable (negative i) u v = true := by
    cases h : negative i <;> decide +kernel
  have rz : ∀ u, ∃ v, signedTable (negative j) u v = false := by rw [ordinary]; decide +kernel
  have cz : ∀ v, ∃ u, signedTable (negative j) u v = false := by rw [ordinary]; decide +kernel
  have lower (s : ℕ) (h : RepSizeAtMost (signedTable (negative j)) s) : 16 ≤ s := by
    obtain ⟨D,hm,hs,repD⟩ := h
    rw [ordinary] at repD
    exact (MonotoneMatrix.ExactSearch.lower_bound_16 D hm repD).trans hs
  have bound := finite_product_factor_excess (fun i => signedTable (negative i)) j
    (Equiv.refl (Fin 6)) (Equiv.refl (Fin 6)) rows cols rp cp rz cz (fun _ => 0) lower
    (s := C.size) ⟨C,mono,le_rfl,rep⟩
  have hn : n = 6^Fintype.card I := by simpa using Fintype.card_congr rows
  have hm : m = 6^Fintype.card I := by simpa using Fintype.card_congr cols
  omega

#print axioms signed_product_gate_bound
end PEqualNP.OneHotMatrix4344976887
