import SixTableCertificates

namespace OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable

def currentTable : Entry := ⟨13192798837,
  ⟨0x40202020202, 0x20203020102000200010000000002010201000000020000000000000102000000000002, 0x20000000000020200000000040002000000000102000200010000020000030001000102, 0x20104000200000200020000000002020200000000020000000000000102000000000002, 0x20000000000010200000000030002000000020000000200020201020000020200020002⟩,
  ⟨0x60202020202, 0x10106010401000100020000000001020102000000020102000000000201000000000002, 0x20000000000020200000000040002000000000102000200030001000002050003020000, 0x10205020002000100020200000001020000000000020200000000000202000000000002, 0x20000000000010200000000030002000000010004000002020201020000000002000200⟩⟩

set_option maxHeartbeats 0 in
theorem current_checked : currentTable.checked = true := by decide +kernel

private theorem current_diagonal (negative : Bool) (i : Fin 6) :
    (currentTable.result negative).decode.diagonal i =
      if i = 5 then (if negative then 3 else 2) else 1 := by
  have all : ∀ (b : Bool) (j : Fin 6), (currentTable.result b).decode.diagonal j =
    (if j = 5 then (if b then 3 else 2) else 1) := by decide +kernel
  exact all negative i

def surviving (K : Type*) [Field K] [DecidableEq K] (negative : Bool) : Nat :=
  if (if negative then (3 : K) else 2) = 0 then 5 else 6

/-- The signed table itself has rank five precisely when the field kills its
last diagonal coefficient, two for the table and three for its complement. -/
theorem signed_price_13192798837 {K X : Type*} [Field K] [DecidableEq K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (p : Fin 2 ↪ X) (negative : Bool) :
    P.price (tableTensor (castTable K (signedMatrix 13192798837 negative))) p =
      dist (p 0) (p 1) * Real.logb 2 (surviving K negative) := by
  apply Entry.price (e := currentTable) current_checked negative P p
  · unfold surviving; split_ifs <;> omega
  · cases negative <;> simp_rw [current_diagonal]
    all_goals
      norm_num [surviving, Fin.sum_univ_succ]
      split_ifs <;> decide +kernel


#print axioms signed_price_13192798837
end OAI.LinearAlgebra.SpectralBooks.FleetCertificates.SixTable
