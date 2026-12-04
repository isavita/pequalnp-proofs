import SixTableData00
import SixTableData01
import SixTableData02
import SixTableData03
import SixTableData04
import SixTableData05
import SixTableData06
import SixTableData07
import SixTableData08
import SixTableData09
import SixTableData10
import SixTableData11
import SixTableData12
import SixTableData13
import SixTableData14
import SixTableData15

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable

/-- The distinct six-by-six truth tables in the accompanying source index. -/
def catalog : List Entry :=
  batch00 ++ batch01 ++ batch02 ++ batch03 ++ batch04 ++ batch05 ++ batch06 ++ batch07 ++ batch08 ++ batch09 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15

private theorem catalog_checked : catalog.all Entry.checked = true := by
  simp only [catalog, List.all_append, batch00_ok, batch01_ok, batch02_ok, batch03_ok, batch04_ok, batch05_ok, batch06_ok, batch07_ok, batch08_ok, batch09_ok, batch10_ok, batch11_ok, batch12_ok, batch13_ok, batch14_ok, batch15_ok, Bool.and_self]

set_option maxHeartbeats 0 in
private theorem first_units : catalog.all (fun e =>
    coefficient e.positive.diagonal 0 == 1 && coefficient e.negative.diagonal 0 == 1) = true := by
  decide +kernel

/-- The integral certificate evaluates the field rank of either signed table. -/
def rankOver (K : Type*) [Field K] [DecidableEq K] (e : Entry) (negative : Bool) : Nat :=
  ∑ i : Fin 6, if ((e.result negative).decode.diagonal i : K) = 0 then 0 else 1

theorem catalog_rank {e : Entry} (member : e ∈ catalog) (negative : Bool) (K : Type*) [Field K] [DecidableEq K] :
    (castTable K (signedMatrix e.bits negative)).rank = rankOver K e negative :=
  IntegralReduction.field_rank (Entry.valid (List.all_eq_true.mp catalog_checked e member) negative) K

theorem catalog_price {e : Entry} (member : e ∈ catalog) (negative : Bool) {K X : Type*}
    [Field K] [DecidableEq K] [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) :
    P.price (tableTensor (castTable K (signedMatrix e.bits negative))) p =
      dist (p 0) (p 1) * Real.logb 2 (rankOver K e negative) := by
  have units := Bool.and_eq_true_iff.mp (List.all_eq_true.mp first_units e member)
  have pivot : (e.result negative).decode.diagonal 0 = 1 := by
    cases negative
    · exact beq_iff_eq.mp units.1
    · exact beq_iff_eq.mp units.2
  apply Entry.price (List.all_eq_true.mp catalog_checked e member) negative P p _ rfl
  have term : (if ((e.result negative).decode.diagonal 0 : K) = 0 then 0 else 1 : Nat) = 1 := by simp [pivot]
  have low := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 6)))
    (f := fun i => if ((e.result negative).decode.diagonal i : K) = 0 then 0 else (1 : Nat))
    (fun i _ => Nat.zero_le _) (Finset.mem_univ 0)
  rw [term] at low
  exact low

def bothFull (K : Type*) [Field K] [DecidableEq K] : Nat :=
  (catalog.filter fun e => rankOver K e false == 6 && rankOver K e true == 6).length

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem catalog_counts :
    catalog.length = 494 ∧ (catalog.map Entry.bits).Nodup ∧
    bothFull ℚ = 137 ∧ bothFull (ZMod 2) = 62 ∧ bothFull (ZMod 3) = 121 := by
  decide +kernel

#print axioms catalog_price
#print axioms catalog_rank
#print axioms catalog_counts
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
