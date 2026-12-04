import RectangleColoring

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
open RectangleColoring

structure CoverCertificate where
  bits : Nat
  negative : Bool
  rectangles : List (Nat × Nat)
  obstruct : List Nat
  deriving Inhabited

def CoverCertificate.table (e : CoverCertificate) (i j : Fin 6) :=
  truthTable e.bits i j != e.negative

def sampleCell (v : Nat) : Fin 6 × Fin 6 := (Fin.ofNat 6 (v/6), Fin.ofNat 6 v)

private def contains (r : Nat × Nat) (i j : Fin 6) :=
  r.1.testBit i.val && r.2.testBit j.val

def CoverCertificate.checked (e : CoverCertificate) : Bool :=
  decide (∀ i j, e.table i j = e.rectangles.any (fun r => contains r i j)) &&
  e.obstruct.all (fun v => e.table (sampleCell v).1 (sampleCell v).2) &&
  !colorable (compatibleAt e.table sampleCell) (e.rectangles.length-1) e.obstruct []

/-- Every listed rectangle cover is attained, and the obstruction certifies
that any cover of the same signed table needs at least as many rectangles. -/
theorem CoverCertificate.exact {e : CoverCertificate} (checked : e.checked = true) :
    HasRectangleCover e.table e.rectangles.length ∧
    ∀ r, HasRectangleCover e.table r → e.rectangles.length ≤ r := by
  simp only [CoverCertificate.checked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at checked
  obtain ⟨⟨represented,pos⟩,no⟩ := checked
  constructor
  · refine ⟨fun i z => (e.rectangles[z.val]).1.testBit i.val,
      fun j z => (e.rectangles[z.val]).2.testBit j.val,?_⟩
    intro i j
    rw [represented,List.any_eq_true]
    constructor
    · rintro ⟨q,mem,yes⟩
      obtain ⟨z,hz,rfl⟩ := List.getElem_of_mem mem
      exact ⟨⟨z,hz⟩,Bool.and_eq_true_iff.mp yes⟩
    · rintro ⟨⟨z,hz⟩,one,two⟩
      exact ⟨e.rectangles[z],List.getElem_mem hz,Bool.and_eq_true_iff.mpr ⟨one,two⟩⟩
  · intro r h
    by_contra small
    have yes := cover_colorable h (show r ≤ e.rectangles.length-1 by omega) sampleCell e.obstruct
      (List.all_eq_true.mp pos)
    simp_all

#print axioms CoverCertificate.exact
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
