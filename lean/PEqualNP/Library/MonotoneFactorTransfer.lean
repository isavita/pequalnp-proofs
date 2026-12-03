import PEqualNP.Library.MonotoneSubmatrix
import Mathlib.Logic.Equiv.Prod

namespace PEqualNP.TensorRectangleCertificate
open PEqualNP.Represents

/-- Splitting off a chosen coordinate expresses the original product as a
Boolean conjunction with the product of the remaining coordinates. -/
private theorem factor_cell {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    (A : ∀ i, X i → Y i → Bool) (j : I) (x : ∀ i, X i) (y : ∀ i, Y i) :
    tableProduct A x y = (A j (x j) (y j) &&
      tableProduct (fun i : {k // k ≠ j} => A i.val) (fun i => x i.val) (fun i => y i.val)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tableProduct,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · exact fun h => ⟨h j,fun i => h i.val⟩
  · rintro ⟨atj,rest⟩ i
    by_cases hi : i = j
    · subst i; exact atj
    · exact rest ⟨i,hi⟩

/-- A price for any named factor of a finite heterogeneous product transfers to
the full one-hot circuit. The remaining factors may all be different. -/
theorem finite_product_factor_excess {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    (A : ∀ i, X i → Y i → Bool) (j : I) {a b n m L s : ℕ}
    (localRows : Fin a ≃ X j) (localCols : Fin b ≃ Y j)
    (rows : Fin n ≃ (∀ i, X i)) (cols : Fin m ≃ (∀ i, Y i))
    (rowPos : ∀ i x, ∃ y, A i x y = true) (colPos : ∀ i y, ∃ x, A i x y = true)
    (rowZero : ∀ x, ∃ y, A j x y = false) (colZero : ∀ y, ∃ x, A j x y = false)
    (base : ∀ i, X i) (lower : ∀ t, RepSizeAtMost (fun u v => A j (localRows u) (localCols v)) t → L ≤ t)
    (rep : RepSizeAtMost (fun u v => tableProduct A (rows u) (cols v)) s) :
    L + (n+m) ≤ s + (a+b) := by
  classical
  let J := {i // i ≠ j}
  let B := tableProduct (fun i : J => A i.val)
  let r := (rows.trans (Equiv.piSplitAt j X)).trans (Equiv.prodCongr localRows.symm (Equiv.refl _))
  let c := (cols.trans (Equiv.piSplitAt j Y)).trans (Equiv.prodCongr localCols.symm (Equiv.refl _))
  have rp (u : Fin a) : ∃ v, A j (localRows u) (localCols v) = true := by
    obtain ⟨y,h⟩ := rowPos j (localRows u)
    exact ⟨localCols.symm y,by simpa using h⟩
  have cp (v : Fin b) : ∃ u, A j (localRows u) (localCols v) = true := by
    obtain ⟨x,h⟩ := colPos j (localCols v)
    exact ⟨localRows.symm x,by simpa using h⟩
  have rz (u : Fin a) : ∃ v, A j (localRows u) (localCols v) = false := by
    obtain ⟨y,h⟩ := rowZero (localRows u)
    exact ⟨localCols.symm y,by simpa using h⟩
  have cz (v : Fin b) : ∃ u, A j (localRows u) (localCols v) = false := by
    obtain ⟨x,h⟩ := colZero (localCols v)
    exact ⟨localRows.symm x,by simpa using h⟩
  have activeR (x : ∀ i : J, X i.val) : ∃ y, B x y = true := by
    choose y hy using fun i : J => rowPos i.val (x i)
    exact ⟨y,by simpa only [B,tableProduct,decide_eq_true_eq] using hy⟩
  have activeC (y : ∀ i : J, Y i.val) : ∃ x, B x y = true := by
    choose x hx using fun i : J => colPos i.val (y i)
    exact ⟨x,by simpa only [B,tableProduct,decide_eq_true_eq] using hx⟩
  obtain ⟨v,hv⟩ := rp (localRows.symm (base j))
  obtain ⟨y,hy⟩ := activeR (fun i => base i.val)
  apply product_factor_excess r c (fun u v => A j (localRows u) (localCols v)) B
    rp rz cp cz activeR activeC ⟨_,v,hv⟩ ⟨_,y,hy⟩ lower
  have cell (u : Fin n) (v : Fin m) := factor_cell A j (rows u) (cols v)
  convert rep using 1
  funext u v
  simpa [r,c,B,J,Equiv.piSplitAt] using (cell u v).symm

#print axioms finite_product_factor_excess
end PEqualNP.TensorRectangleCertificate
