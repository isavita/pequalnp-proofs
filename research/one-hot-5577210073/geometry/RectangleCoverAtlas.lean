import RectangleCoverData00
import RectangleCoverData01
import RectangleCoverData02
import RectangleCoverData03
import RectangleCoverData04
import RectangleCoverData05
import RectangleCoverData06
import RectangleCoverData07

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable

/-- A cover and a coloring obstruction for each signed table in the rank catalogue. -/
def coverAtlas : List CoverCertificate :=
  coverBatch00 ++ coverBatch01 ++ coverBatch02 ++ coverBatch03 ++ coverBatch04 ++ coverBatch05 ++ coverBatch06 ++ coverBatch07

private theorem atlas_valid : coverAtlas.all CoverCertificate.checked = true := by
  simp only [coverAtlas,List.all_append,coverBatch00_ok,coverBatch01_ok,coverBatch02_ok,coverBatch03_ok,coverBatch04_ok,coverBatch05_ok,coverBatch06_ok,coverBatch07_ok,Bool.and_self]

set_option maxHeartbeats 0 in
/-- Catalogue correspondence, with positive and complementary tables interleaved. -/
theorem cover_atlas_keys : coverAtlas.map (fun e => (e.bits,e.negative)) =
    catalog.flatMap (fun e => [(e.bits,false),(e.bits,true)]) := by
  decide +kernel

def coverLookup (bits : Nat) (negative : Bool) : Option Nat :=
  (coverAtlas.find? (fun e => e.bits == bits && e.negative == negative)).map
    (fun e => e.rectangles.length)

/-- A successful lookup yields an attained cover size and a lower bound
valid for every cover of the same signed table. -/
theorem cover_lookup_exact {bits k : Nat} {negative : Bool} (h : coverLookup bits negative = some k) :
    let A := fun i j => truthTable bits i j != negative
    HasRectangleCover A k ∧ ∀ r, HasRectangleCover A r → k ≤ r := by
  unfold coverLookup at h
  cases hit : coverAtlas.find? (fun e => e.bits == bits && e.negative == negative) with
  | none => simp [hit] at h
  | some e =>
    simp only [hit,Option.map_some,Option.some.injEq] at h
    have matchKey := List.find?_some (p := fun c : CoverCertificate => c.bits == bits && c.negative == negative) hit
    obtain ⟨b,sgn⟩ := Bool.and_eq_true_iff.mp matchKey
    have hbits : e.bits = bits := beq_iff_eq.mp b
    have hsign : e.negative = negative := beq_iff_eq.mp sgn
    subst bits negative
    have valid := List.all_eq_true.mp atlas_valid e (List.mem_of_find?_eq_some hit)
    have x := CoverCertificate.exact valid
    have tableEq : e.table = (fun i j => truthTable e.bits i j != e.negative) := by
      funext i j
      rfl
    rw [tableEq,h] at x
    exact x

/-- Every original catalogue entry has a checked cover for either sign. -/
theorem cover_lookup_exists {e : Entry} (mem : e ∈ catalog) (b : Bool) :
    ∃ r, coverLookup e.bits b = some r := by
  have found : (e.bits,b) ∈ coverAtlas.map (fun d => (d.bits,d.negative)) := by
    rw [cover_atlas_keys]
    apply List.mem_flatMap.mpr
    exact ⟨e,mem,by cases b <;> simp⟩
  obtain ⟨c,hc,same⟩ := List.mem_map.mp found
  have predicate : (c.bits == e.bits && c.negative == b) = true := by
    simp [show c.bits = e.bits from congrArg Prod.fst same,
      show c.negative = b from congrArg Prod.snd same]
  unfold coverLookup
  cases hit : coverAtlas.find? (fun d => d.bits == e.bits && d.negative == b) with
  | none =>
    have no := List.find?_eq_none.mp hit c hc
    simp [predicate] at no
  | some c => exact ⟨_,rfl⟩

def numberWithCover (k : Nat) := (coverAtlas.filter fun e => e.rectangles.length == k).length

set_option maxHeartbeats 0 in
theorem cover_number_counts :
    (numberWithCover 3,numberWithCover 4,numberWithCover 5,numberWithCover 6) =
      (13,230,628,117) ∧ coverAtlas.length = 988 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem active_rectangle_cover (b : Bool) :
    let A := fun i j => truthTable 13192798837 i j != b
    HasRectangleCover A 6 ∧ ∀ r, HasRectangleCover A r → 6 ≤ r := by
  apply cover_lookup_exact
  cases b <;> decide +kernel

#print axioms cover_atlas_keys
#print axioms cover_lookup_exact
#print axioms cover_lookup_exists
#print axioms cover_number_counts
#print axioms active_rectangle_cover
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
