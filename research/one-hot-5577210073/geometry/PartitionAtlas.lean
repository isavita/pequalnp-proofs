import PartitionData00
import PartitionData01
import PartitionData02
import PartitionData03
import PartitionData04
import PartitionData05
import PartitionData06
import PartitionData07

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable

/-- A disjoint rectangle partition and a coloring obstruction for each signed table in the rank catalogue. -/
def partitionAtlas : List CoverCertificate :=
  partitionBatch00 ++ partitionBatch01 ++ partitionBatch02 ++ partitionBatch03 ++ partitionBatch04 ++ partitionBatch05 ++ partitionBatch06 ++ partitionBatch07

private theorem atlas_valid : partitionAtlas.all CoverCertificate.partitionChecked = true := by
  simp only [partitionAtlas,List.all_append,partitionBatch00_ok,partitionBatch01_ok,partitionBatch02_ok,partitionBatch03_ok,partitionBatch04_ok,partitionBatch05_ok,partitionBatch06_ok,partitionBatch07_ok,Bool.and_self]

set_option maxHeartbeats 0 in
/-- Catalogue correspondence, with positive and complementary tables interleaved. -/
theorem partition_atlas_keys : partitionAtlas.map (fun e => (e.bits,e.negative)) =
    catalog.flatMap (fun e => [(e.bits,false),(e.bits,true)]) := by
  decide +kernel

def partitionLookup (bits : Nat) (negative : Bool) : Option Nat :=
  (partitionAtlas.find? (fun e => e.bits == bits && e.negative == negative)).map
    (fun e => e.rectangles.length)

/-- A successful lookup yields an attained partition size and a lower bound
valid for every partition of the same signed table. -/
theorem partition_lookup_exact {bits k : Nat} {negative : Bool} (h : partitionLookup bits negative = some k) :
    let A := fun i j => truthTable bits i j != negative
    HasRectanglePartition A k ∧ ∀ r, HasRectanglePartition A r → k ≤ r := by
  unfold partitionLookup at h
  cases hit : partitionAtlas.find? (fun e => e.bits == bits && e.negative == negative) with
  | none => simp [hit] at h
  | some e =>
    simp only [hit,Option.map_some,Option.some.injEq] at h
    have matchKey := List.find?_some (p := fun c : CoverCertificate => c.bits == bits && c.negative == negative) hit
    obtain ⟨b,sgn⟩ := Bool.and_eq_true_iff.mp matchKey
    have hbits : e.bits = bits := beq_iff_eq.mp b
    have hsign : e.negative = negative := beq_iff_eq.mp sgn
    subst bits negative
    have valid := List.all_eq_true.mp atlas_valid e (List.mem_of_find?_eq_some hit)
    have x := CoverCertificate.partition_exact valid
    have tableEq : e.table = (fun i j => truthTable e.bits i j != e.negative) := by
      funext i j
      rfl
    rw [tableEq,h] at x
    exact x

/-- Every original catalogue entry has a checked partition for either sign. -/
theorem partition_lookup_exists {e : Entry} (mem : e ∈ catalog) (b : Bool) :
    ∃ r, partitionLookup e.bits b = some r := by
  have found : (e.bits,b) ∈ partitionAtlas.map (fun d => (d.bits,d.negative)) := by
    rw [partition_atlas_keys]
    apply List.mem_flatMap.mpr
    exact ⟨e,mem,by cases b <;> simp⟩
  obtain ⟨c,hc,same⟩ := List.mem_map.mp found
  have predicate : (c.bits == e.bits && c.negative == b) = true := by
    simp [show c.bits = e.bits from congrArg Prod.fst same,
      show c.negative = b from congrArg Prod.snd same]
  unfold partitionLookup
  cases hit : partitionAtlas.find? (fun d => d.bits == e.bits && d.negative == b) with
  | none =>
    have no := List.find?_eq_none.mp hit c hc
    simp [predicate] at no
  | some c => exact ⟨_,rfl⟩

def numberWithPartition (k : Nat) := (partitionAtlas.filter fun e => e.rectangles.length == k).length

set_option maxHeartbeats 0 in
theorem partition_number_counts :
    (numberWithPartition 3,numberWithPartition 4,numberWithPartition 5,numberWithPartition 6) =
      (5,76,508,399) ∧ partitionAtlas.length = 988 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem active_rectangle_partition (b : Bool) :
    let A := fun i j => truthTable 13192798837 i j != b
    HasRectanglePartition A 6 ∧ ∀ r, HasRectanglePartition A r → 6 ≤ r := by
  apply partition_lookup_exact
  cases b <;> decide +kernel

#print axioms partition_atlas_keys
#print axioms partition_lookup_exact
#print axioms partition_lookup_exists
#print axioms partition_number_counts
#print axioms active_rectangle_partition
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
