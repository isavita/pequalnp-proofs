import MatrixCircuitRank
import FleetSixTableCatalog

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.GeometricCircuitCertificate

def truthTable (bits : Nat) (i j : Fin 6) : Bool := bits.testBit (6 * i.val + j.val)

/-- A Boolean circuit for the original table obeys the rank bound for either
scalar encoding. Taking the complement in this test costs no circuit gates. -/
theorem signed_rank_gate_bound (bits : Nat) (negative : Bool) (K : Type*) [Field K]
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (rep : Represents.Represents (truthTable bits) C) :
    2 * (castTable K (signedMatrix bits negative)).rank ≤ C.size + 3 := by
  let code := fun b : Bool => if b != negative then (1 : K) else 0
  have same : castTable K (signedMatrix bits negative) = Matrix.of (fun i j => code (truthTable bits i j)) := by
    ext i j
    simp only [castTable,Matrix.map_apply,signedMatrix,Matrix.of_apply,truthTable,code]
    split <;> simp
  rw [same]
  exact matrix_rank_gate_bound _ code C fan rep

/-- The larger signed rank over the chosen field is valid for every calculator
of the original table, irrespective of how many negations it contains. -/
theorem catalog_gate_bound {e : Entry} (member : e ∈ catalog) (K : Type*) [Field K] [DecidableEq K]
    (C : Circuit) (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (rep : Represents.Represents (truthTable e.bits) C) :
    2 * max (rankOver K e false) (rankOver K e true) ≤ C.size + 3 := by
  have bound (b : Bool) := signed_rank_gate_bound e.bits b K C fan rep
  simp only [catalog_rank member] at bound
  rcases le_total (rankOver K e false) (rankOver K e true) with h | h
  · simpa [max_eq_right h] using bound true
  · simpa [max_eq_left h] using bound false

def rankLowerBound (e : Entry) : Nat := 2 * max (rankOver ℚ e false) (rankOver ℚ e true) - 3

def numberAt (gates : Nat) : Nat := (catalog.filter (fun e => rankLowerBound e == gates)).length

theorem rankLowerBound_sound {e : Entry} (member : e ∈ catalog) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2) (rep : Represents.Represents (truthTable e.bits) C) :
    rankLowerBound e ≤ C.size := by
  have h := catalog_gate_bound member ℚ C fan rep
  unfold rankLowerBound
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem rankLowerBound_counts :
    numberAt 9 = 255 ∧ numberAt 7 = 219 ∧ numberAt 5 = 19 ∧ numberAt 3 = 1 := by
  decide +kernel

#print axioms signed_rank_gate_bound
#print axioms catalog_gate_bound
#print axioms rankLowerBound_sound
#print axioms rankLowerBound_counts
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
