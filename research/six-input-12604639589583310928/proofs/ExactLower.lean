import PhysicalThirteen
import VerifiedCostBounds
import PriceVoucherVerified
import PhysicalJobVerified

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

private lemma excludedRoot : Excludes target (11,2,varTabs) := by
  have ready (i : Nat) (hi : i < 23112) : ValidTicket full64 target (voucher i) := by
    apply entrySound priceBounds
    exact sectionResult allPriceVoucher i (Nat.zero_le _) (by simpa using hi)
  have result := tableSound (size := 8219) ready (fun i hi => sectionResult allPhysicalJob i (Nat.zero_le _) (by simpa using hi))
  have root := result 8218 (by decide)
  have head : gateState 8218 = (11,2,varTabs) := by decide +kernel
  exact head ▸ root

/-- No AND/OR/NOT circuit of size at most thirteen computes this table. -/
theorem minimum_fourteen (s : ℕ) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) :
    14 ≤ s := by
  obtain ⟨C,legal,size,computes⟩ := hs
  obtain ⟨S,k,n,sub,hk,hn,live⟩ := circuit_live legal computes
    (by decide : wire target = target) (by decide : trivW false full64 target = false)
  have start := uniqueStart (by decide +kernel : allInputs target = true) live sub
  have binaries := lowU_to_circ_lb RootEleven.result (by decide) C legal (fun h => by cases h) computes
  have negs := two_negations legal computes
  have count := countP_split C.gates
  change C.gates.length ≤ s at size
  rw [start] at live
  by_contra! tooSmall
  exact excludedRoot k n (show k ≤ 11 by omega) (show n ≤ 2 by omega) live

end SixInput128114.Certificates
