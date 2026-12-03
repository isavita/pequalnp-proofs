import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis4 : List ℕ := [1472, 94208, 385875968, 1090523200, 4362092800, 17448371200]

theorem cut4_0 : localRefute shapeBasis4 23991510400 8 1 := verifiedCut (by decide +kernel)

theorem cut4_1 : localRefute shapeBasis4 24696157632 6 1 := verifiedCut (by decide +kernel)

theorem cut4_2 : localRefute shapeBasis4 25082032128 6 1 := verifiedCut (by decide +kernel)

theorem cut4_3 : localRefute shapeBasis4 7633662400 6 1 := verifiedCut (by decide +kernel)

theorem cut4_4 : localRefute shapeBasis4 20719940800 6 1 := verifiedCut (by decide +kernel)

theorem cut4_5 : localRefute shapeBasis4 25081939392 6 1 := verifiedCut (by decide +kernel)

theorem cut4_6 : localRefute shapeBasis4 22900987200 7 1 := verifiedCut (by decide +kernel)

def cuts4 : List (ℕ × ℕ) := [(23991510400, 9), (24696157632, 7), (25082032128, 7), (7633662400, 7), (20719940800, 7), (25081939392, 7), (22900987200, 8)]

abbrev val4 := TARGET_FULL &&& 25082033600
abbrev opp4 := 25082033600 ^^^ val4
abbrev pairs4 := 2 ^ (mkPairs 25082033600 val4 (List.range NM)).length - 1
abbrev guard4 := packedGuard cuts4.length
abbrev cash4 := packedBInit 10 cuts4
def words4 := inputWords shapeBasis4 25082033600 val4 cuts4
def starts4 := initialStates words4 pairs4 guard4 cash4 10
def childrenB4 := starts4.flatMap (kidsLB 25082033600 pairs4 guard4 9)
def childrenU4 := starts4.flatMap (kidsLU 25082033600 pairs4 guard4 9)
def failB4 (s : St) := !noptF 25082033600 val4 opp4 pairs4 guard4 9 1 s.ls s.pz s.ws
def failU4 (s : St) := !noptF 25082033600 val4 opp4 pairs4 guard4 9 0 s.ls s.pz s.ws

#eval (starts4.length, childrenB4.length, childrenU4.length)
end PEqualNP.Outside.V_meta_124687__k15
