import GridTransfer
import GridCuts

namespace PEqualNP.Outside.V_meta_124687__k15

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shapeBasis5 : List ℕ := [3456, 14155776, 905969664, 34087040, 68174080, 272696320]

theorem cut5_0 : localRefute shapeBasis5 852176000 7 1 := verifiedCut (by decide +kernel)

theorem cut5_1 : localRefute shapeBasis5 906194304 7 1 := verifiedCut (by decide +kernel)

theorem cut5_2 : localRefute shapeBasis5 805502976 3 1 := verifiedCut (by decide +kernel)

theorem cut5_3 : localRefute shapeBasis5 10119552 5 1 := verifiedCut (by decide +kernel)

theorem cut5_4 : localRefute shapeBasis5 886263040 6 1 := verifiedCut (by decide +kernel)

theorem cut5_5 : localRefute shapeBasis5 920346624 6 1 := verifiedCut (by decide +kernel)

theorem cut5_6 : localRefute shapeBasis5 852172800 5 1 := verifiedCut (by decide +kernel)

def cuts5 : List (ℕ × ℕ) := [(852176000, 8), (906194304, 8), (805502976, 4), (10119552, 6), (886263040, 7), (920346624, 7), (852172800, 6)]

abbrev val5 := TARGET_FULL &&& 920350080
abbrev opp5 := 920350080 ^^^ val5
abbrev pairs5 := 2 ^ (mkPairs 920350080 val5 (List.range NM)).length - 1
abbrev guard5 := packedGuard cuts5.length
abbrev cash5 := packedBInit 10 cuts5
def words5 := inputWords shapeBasis5 920350080 val5 cuts5
def starts5 := initialStates words5 pairs5 guard5 cash5 10
def childrenB5 := starts5.flatMap (kidsLB 920350080 pairs5 guard5 9)
def childrenU5 := starts5.flatMap (kidsLU 920350080 pairs5 guard5 9)
def failB5 (s : St) := !noptF 920350080 val5 opp5 pairs5 guard5 9 1 s.ls s.pz s.ws
def failU5 (s : St) := !noptF 920350080 val5 opp5 pairs5 guard5 9 0 s.ls s.pz s.ws

#eval (starts5.length, childrenB5.length, childrenU5.length)
end PEqualNP.Outside.V_meta_124687__k15
