import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis7 : List ℕ := [1984, 126976, 520093696, 1090523200, 2181046400, 4362092800, 8724185600]

theorem cut7_0 : localRefute shapeBasis7 23991510400 8 1 := verifiedCut (by decide +kernel)

theorem cut7_1 : localRefute shapeBasis7 20719939584 6 1 := verifiedCut (by decide +kernel)

theorem cut7_2 : localRefute shapeBasis7 27263078400 6 1 := verifiedCut (by decide +kernel)

theorem cut7_3 : localRefute shapeBasis7 22900987200 7 1 := verifiedCut (by decide +kernel)

theorem cut7_4 : localRefute shapeBasis7 28353603200 7 1 := verifiedCut (by decide +kernel)

theorem cut7_5 : localRefute shapeBasis7 30534649600 7 1 := verifiedCut (by decide +kernel)

theorem cut7_6 : localRefute shapeBasis7 33806217216 8 1 := verifiedCut (by decide +kernel)

def cuts7 : List (ℕ × ℕ) := [(23991510400, 9), (20719939584, 7), (27263078400, 7), (22900987200, 8), (28353603200, 8), (30534649600, 8), (33806217216, 9)]

abbrev val7 := TARGET_FULL &&& 33806219200
abbrev opp7 := 33806219200 ^^^ val7
abbrev pairs7 := 2 ^ (mkPairs 33806219200 val7 (List.range NM)).length - 1
abbrev guard7 := packedGuard cuts7.length
abbrev cash7 := packedBInit 11 cuts7
def words7 := inputWords shapeBasis7 33806219200 val7 cuts7
def starts7 := initialStates words7 pairs7 guard7 cash7 11
def childrenB7 := starts7.flatMap (kidsLB 33806219200 pairs7 guard7 10)
def childrenU7 := starts7.flatMap (kidsLU 33806219200 pairs7 guard7 10)
def failB7 (s : St) := !noptF 33806219200 val7 opp7 pairs7 guard7 10 1 s.ls s.pz s.ws
def failU7 (s : St) := !noptF 33806219200 val7 opp7 pairs7 guard7 10 0 s.ls s.pz s.ws

#eval (starts7.length, childrenB7.length, childrenU7.length)
end PEqualNP.Outside.V_meta_124687__k15
