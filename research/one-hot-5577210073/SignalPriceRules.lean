import RawSignalCharge
import ProducerRosterFull
namespace MonotoneMatrix5577210073.SignalPrices
open RosterReplay StrongSignals PEqualNP.OrGateSynthesis
set_option maxHeartbeats 0
set_option maxRecDepth 32000

def capacity (ps : List (Nat × Nat)) :=
  18 - (ps.length + ps.countP PEqualNP.Outside.V_meta_124220__k18_search.Target.Producer.twoLive)

theorem price_of_witness (fam : List (Nat × Nat)) (words : List Nat)
    (yes : let ps := projectFamily fam
           witness (sources ps) (requests ps) (capacity ps) words = true) :
    costCheck (projectFamily fam) = true := by
  exact (full_budget_iff (List.nodup_dedup _)).mpr (witness_sound yes)

theorem price_of_rejection (fam : List (Nat × Nat)) (menus : List Menu)
    (no : let ps := projectFamily fam
          rejection (sources ps) (requests ps) (capacity ps) menus = true) :
    costCheck (projectFamily fam) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact rejection_sound (List.nodup_dedup _) no ((full_budget_iff (List.nodup_dedup _)).mp yes)

#print axioms price_of_rejection
#print axioms price_of_witness
end MonotoneMatrix5577210073.SignalPrices
