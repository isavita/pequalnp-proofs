import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis6 : List ℕ := [3648, 233472, 956301312, 16781377, 134251016, 537004064]

theorem cut6_0 : localRefute shapeBasis6 203889 7 1 := verifiedCut (by decide +kernel)

theorem cut6_1 : localRefute shapeBasis6 237177 8 1 := verifiedCut (by decide +kernel)

theorem cut6_2 : localRefute shapeBasis6 419532825 6 1 := verifiedCut (by decide +kernel)

theorem cut6_3 : localRefute shapeBasis6 939527736 6 1 := verifiedCut (by decide +kernel)

theorem cut6_4 : localRefute shapeBasis6 939753528 6 1 := verifiedCut (by decide +kernel)

theorem cut6_5 : localRefute shapeBasis6 419534425 7 1 := verifiedCut (by decide +kernel)

theorem cut6_6 : localRefute shapeBasis6 939757112 7 1 := verifiedCut (by decide +kernel)

def cuts6 : List (ℕ × ℕ) := [(203889, 8), (237177, 9), (419532825, 7), (939527736, 7), (939753528, 7), (419534425, 8), (939757112, 8)]

abbrev val6 := TARGET_FULL &&& 956538489
abbrev opp6 := 956538489 ^^^ val6
abbrev pairs6 := 2 ^ (mkPairs 956538489 val6 (List.range NM)).length - 1
abbrev guard6 := packedGuard cuts6.length
abbrev cash6 := packedBInit 10 cuts6
def words6 := inputWords shapeBasis6 956538489 val6 cuts6
def starts6 := initialStates words6 pairs6 guard6 cash6 10
def childrenB6 := starts6.flatMap (kidsLB 956538489 pairs6 guard6 9)
def childrenU6 := starts6.flatMap (kidsLU 956538489 pairs6 guard6 9)
def failB6 (s : St) := !noptF 956538489 val6 opp6 pairs6 guard6 9 1 s.ls s.pz s.ws
def failU6 (s : St) := !noptF 956538489 val6 opp6 pairs6 guard6 9 0 s.ls s.pz s.ws

#eval (starts6.length, childrenB6.length, childrenU6.length)
end PEqualNP.Outside.V_meta_124687__k15
