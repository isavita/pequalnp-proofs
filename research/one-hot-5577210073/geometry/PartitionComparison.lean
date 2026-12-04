import PartitionAtlas
import RectangleCoverAtlas

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable

private def signedRanks := catalog.flatMap fun e =>
  [(e.bits,false,rankOver ℚ e false),(e.bits,true,rankOver ℚ e true)]

/-- Signed tables where the exact partition number exceeds both the rational
indicator rank and the exact overlapping cover number. -/
def strictPartitionGaps : List (Nat × Bool) :=
  ((signedRanks.zip coverAtlas).zip partitionAtlas).filterMap fun ((row,cover),part) =>
    if max row.2.2 cover.rectangles.length < part.rectangles.length then some (row.1,row.2.1) else none

theorem comparison_keys :
    signedRanks.map (fun r => (r.1,r.2.1)) = coverAtlas.map (fun e => (e.bits,e.negative)) ∧
    signedRanks.map (fun r => (r.1,r.2.1)) = partitionAtlas.map (fun e => (e.bits,e.negative)) := by
  rw [cover_atlas_keys,partition_atlas_keys]
  constructor <;> simp [signedRanks,List.map_flatMap]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem strict_partition_gaps :
    strictPartitionGaps = [(4006711319,true),(14123931407,true),(16411503656,true),
      (17057040244,false),(19491975612,false)] := by decide +kernel

/-- The three values being compared bound or attain the same signed Boolean
table for any catalogue entry and either choice of sign. -/
theorem lookup_partition_comparison {e : Entry} (member : e ∈ catalog) {b : Bool} {c p : Nat}
    (hc : coverLookup e.bits b = some c) (hp : partitionLookup e.bits b = some p) :
    let A := fun i j => truthTable e.bits i j != b
    HasRectangleCover A c ∧ (∀ s, HasRectangleCover A s → c ≤ s) ∧
      HasRectanglePartition A p ∧ (∀ s, HasRectanglePartition A s → p ≤ s) ∧
      max (rankOver ℚ e b) c ≤ p := by
  let A := fun i j => truthTable e.bits i j != b
  obtain ⟨cover,minCover⟩ := cover_lookup_exact hc
  obtain ⟨part,minPart⟩ := partition_lookup_exact hp
  refine ⟨cover,minCover,part,minPart,max_le ?_ (minCover p part.cover)⟩
  have eq : castTable ℚ (signedMatrix e.bits b) = indicatorMatrix ℚ A true := by
    ext i j
    change ((if e.bits.testBit (6*i.val+j.val) != b then (1:ℤ) else 0 : ℤ) : ℚ) =
      if (e.bits.testBit (6*i.val+j.val) != b) = true then (1:ℚ) else 0
    split <;> norm_num
  rw [←catalog_rank member b ℚ,eq]
  exact partition_indicator_rank_le part

#print axioms comparison_keys
#print axioms strict_partition_gaps
#print axioms lookup_partition_comparison
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
