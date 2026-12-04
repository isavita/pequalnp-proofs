import RectangleCoverCertificate
import PartitionColoring

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
open RectangleColoring PartitionColoring

private def CoverCertificate.active (e : CoverCertificate) (i j : Fin 6) :=
  Finset.univ.filter fun z : Fin e.rectangles.length =>
    (e.rectangles[z.val]).1.testBit i.val && (e.rectangles[z.val]).2.testBit j.val

def CoverCertificate.partitionChecked (e : CoverCertificate) : Bool :=
  decide (∀ i j, (e.active i j).card = if e.table i j then 1 else 0) &&
    e.obstruct.all (fun v => e.table (sampleCell v).1 (sampleCell v).2) &&
    !possible sampleCell (compatibleAt e.table sampleCell) (e.rectangles.length-1) e.obstruct []

/-- The rectangles cover every positive cell exactly once. The disjoint-hull
color search excludes a smaller partition on the specified positive cells. -/
theorem CoverCertificate.partition_exact {e : CoverCertificate} (valid : e.partitionChecked = true) :
    HasRectanglePartition e.table e.rectangles.length ∧
      ∀ r, HasRectanglePartition e.table r → e.rectangles.length ≤ r := by
  simp only [CoverCertificate.partitionChecked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at valid
  obtain ⟨⟨counts,pos⟩,no⟩ := valid
  constructor
  · refine ⟨fun i z => (e.rectangles[z.val]).1.testBit i.val,
      fun j z => (e.rectangles[z.val]).2.testBit j.val,?_,?_⟩
    · intro i j
      have live : e.table i j = true ↔ 0 < (e.active i j).card := by
        rw [counts]; cases e.table i j <;> decide
      rw [live,Finset.card_pos]
      simp [Finset.Nonempty,CoverCertificate.active]
    · intro i j a b ra ca rb cb
      have low : (e.active i j).card ≤ 1 := by rw [counts]; cases e.table i j <;> decide
      apply Finset.card_le_one.mp low
      · simp [CoverCertificate.active,ra,ca]
      · simp [CoverCertificate.active,rb,cb]
  · intro r h
    by_contra small
    have ok := partition_possible h (show r ≤ e.rectangles.length-1 by omega) sampleCell e.obstruct
      (List.all_eq_true.mp pos)
    simp_all

#print axioms CoverCertificate.partition_exact
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
