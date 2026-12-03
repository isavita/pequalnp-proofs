import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis8 : List ℕ := [31, 126976, 8126464, 266305, 532610, 1065220, 4260880]

theorem cut8_0 : localRefute shapeBasis8 120669 8 1 := verifiedCut (by decide +kernel)

theorem cut8_1 : localRefute shapeBasis8 124830 7 1 := verifiedCut (by decide +kernel)

theorem cut8_2 : localRefute shapeBasis8 7866270 7 1 := verifiedCut (by decide +kernel)

theorem cut8_3 : localRefute shapeBasis8 62415 7 1 := verifiedCut (by decide +kernel)

theorem cut8_4 : localRefute shapeBasis8 3994560 7 1 := verifiedCut (by decide +kernel)

theorem cut8_5 : localRefute shapeBasis8 7722845 8 1 := verifiedCut (by decide +kernel)

theorem cut8_6 : localRefute shapeBasis8 112347 7 1 := verifiedCut (by decide +kernel)

def cuts8 : List (ℕ × ℕ) := [(120669, 9), (124830, 8), (7866270, 8), (62415, 8), (3994560, 8), (7722845, 9), (112347, 8)]

abbrev val8 := TARGET_FULL &&& 8255455
abbrev opp8 := 8255455 ^^^ val8
abbrev pairs8 := 2 ^ (mkPairs 8255455 val8 (List.range NM)).length - 1
abbrev guard8 := packedGuard cuts8.length
abbrev cash8 := packedBInit 11 cuts8
def words8 := inputWords shapeBasis8 8255455 val8 cuts8
def starts8 := initialStates words8 pairs8 guard8 cash8 11
def childrenB8 := starts8.flatMap (kidsLB 8255455 pairs8 guard8 10)
def childrenU8 := starts8.flatMap (kidsLU 8255455 pairs8 guard8 10)
def failB8 (s : St) := !noptF 8255455 val8 opp8 pairs8 guard8 10 1 s.ls s.pz s.ws
def failU8 (s : St) := !noptF 8255455 val8 opp8 pairs8 guard8 10 0 s.ls s.pz s.ws

#eval (starts8.length, childrenB8.length, childrenU8.length)
end PEqualNP.Outside.V_meta_124687__k15
