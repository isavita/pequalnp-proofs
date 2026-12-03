import RowSlice0096

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9
def group27_1States : List Position := (readCodes 4 0xb42842b32732).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group27_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [100, 1120], .cut 5 [100, 1120], .cut 3 [100, 1120], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState27 :=
  joinSelected (ps := (group27_0States ++ ([nodeState28] ++ ([nodeState29] ++ (group27_1States ++ []))))) (codes := (readCodes 75 0xbab823823087927087087823087bab92792300086486369c82369c69c86469c0008238230000000c7ba7823823787e2b787787823787ba7e2be237870870870dcbab0dc0dc087087787bab6877870007870dc69c0dc0dc00009c78769c787000787787907ba7907907787787000ba785c)) (by decide) (by decide) (by decide +kernel) (verified_append group27_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [nodeState28] from ⟨nodeBound28, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [nodeState29] from ⟨nodeBound29, True.intro⟩) (verified_append group27_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro)))))

def group26_0States : List Position := (readCodes 14 0xb53853b43743732532b51751731531721a21921521).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 2 [67], .cut 2 [67], .cut 2 [67], .cut 0 [], .cut 4 [100], .cut 1 [3203], .cut 1 [], .cut 2 [67], .cut 2 [67], .cut 5 [100], .cut 5 [100], .cut 3 [100], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState26 :=
  joinSelected (ps := ([nodeState27] ++ (group26_0States ++ []))) (codes := (readCodes 114 0xbabc23c23087d27087087c23087babd27d23000c64c6369cc2369c69cc6469c000c23c230000000c7ba7c23c23797e2b797797c23797ba7e2be237970870874dc28f08f4dc08708779728f2877970007974dc69c4dc4dc00049c79769c79700000082378f0870872dc4970972dc08708778f49748778f00078f2dc69c2dc2dc00029c78f69c78f78f00078700079778700000000078f79778fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append group26_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro)))

def group25_1States : List Position := (readCodes 25 0xd53c53853f43b43743f52e52d52c52f42e42d42c42f32732e32d32532c32f51b51e51d51c51).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group25_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 3 [], .cut 3 [], .cut 3 []] (by decide +kernel)

def group25_2States : List Position := (readCodes 1 0xe53).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group25_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 []] (by decide +kernel)

def nodeState31 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xf0f0f0f0c0c0c0c, 0x1111111144444444, 0x131313134c4c4c4c], 1229782939106296900, 723401728347080712, 1374463284883508300, 3)

def group31_0States : List Position := (readCodes 8 0x643443742542741541b40840).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group31_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2052], .cut 1 [2052], .cut 1 [3], .cut 1 [2051], .cut 2 [2051], .cut 2 [2051], .cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState32 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0x30303030c0c0c0c, 0xf0f0f0f0c0c0c0c, 0x1111111144444444], 217020518665817100, 1085102592520621068, 1374463284883508300, 0)

def group32_0States : List Position := (readCodes 1 0x130).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState32)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group32_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group32_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound32 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState32 :=
  joinSelected (ps := (group32_0States ++ [])) (codes := (readCodes 17 0x69c82369c8630877974dc4dc79778f2dc2dc78f9070e3000907)) (by decide) (by decide) (by decide +kernel) (verified_append group32_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro))

def group31_1States : List Position := (readCodes 3 0xb54754653).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState31)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group31_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group31_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 3 [3200], .cut 1 [4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound31 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState31 :=
  joinSelected (ps := (group31_0States ++ ([nodeState32] ++ (group31_1States ++ [])))) (codes := (readCodes 63 0x823bab863863087000087087863087bab000babbab69c69c08700008708769c087bab0000c74dc00049c79769c7977970007974dc69c4dc2dc00029c78f69c78f78f00078f2dc69c2dc00069c69c907e3a90790769c907000e3ae1c)) (by decide) (by decide) (by decide +kernel) (verified_append group31_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState32] from ⟨nodeBound32, True.intro⟩) (verified_append group31_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))))

def nodeState33 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x1111111144444444, 0x131313134c4c4c4c], 1229782939106296900, 723401728347080712, 1374463284883508300, 3)

def group33_0States : List Position := (readCodes 2 0x350050).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState33)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group33_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group33_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2052], .cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound33 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState33 :=
  joinSelected (ps := (group33_0States ++ [])) (codes := (readCodes 22 0x823864087087babbab087087bab69c4dc7977974dc2dc78f78f2dc000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group33_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def nodeState34 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0x30303030c0c0c0c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 217020518665817100, 1085102592520621068, 1374463284883508300, 0)

def group34_0States : List Position := (readCodes 4 0x243043230130).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState34)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group34_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group34_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [2084], .cut 1 [4], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound34 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState34 :=
  joinSelected (ps := (group34_0States ++ [])) (codes := (readCodes 21 0xbab92792382308769c00069c0007974dc4dc79778f2dc2dc78f907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group34_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))

def group25_3States : List Position := (readCodes 3 0xf54e54d54).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_3 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group25_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 [], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound25 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState25 :=
  joinSelected (ps := (group25_0States ++ ([nodeState26] ++ (group25_1States ++ (group25_2States ++ ([nodeState31] ++ ([nodeState33] ++ ([nodeState34] ++ (group25_3States ++ []))))))))) (codes := (readCodes 152 0xbab823823000087927087000087823087000bab92792300000086486300069c82369c00069c86469c0000008238230000000000c7000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870007970007970004dc69c4dc0004dc00049c00079769c79700000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078f00078f0002dc69c2dc0002dc00029c00078f69c78f00078fba7787000000797787000000ba7ba700078f79778f000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group25_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState26] from ⟨nodeBound26, True.intro⟩) (verified_append group25_1 (verified_append group25_2 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState33] from ⟨nodeBound33, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState34] from ⟨nodeBound34, True.intro⟩) (verified_append group25_3 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro)))))))))

end Rows5f5f5f5f4c4c4c4ch9

end SixInput128114
