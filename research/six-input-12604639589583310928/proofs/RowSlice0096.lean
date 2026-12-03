import RowSlice0095

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rows5f5f5f5f4c4c4c4ch9
def nodeState22 : Position := ([0x40404040, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 1374463284883508300, 1280068684, 1374463283603439616, 1)

def group22_0States : List Position := (readCodes 15 0x853b43743742542732532b51851731531a21921b50750).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group22_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [36], .cut 2 [2083], .cut 2 [2083], .cut 11 [36], .cut 4 [2084], .cut 8 [], .cut 1 [2084], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 5 [2052], .cut 5 [2052], .cut 3 [2084]] (by decide +kernel)

def nodeState23 : Position := ([0x40404040, 0x5f5f00004c4c, 0x5f005f004c004c, 0xf0f0f0f0c0c0c0c, 0x1111111144444444, 0x131313134c4c4c4c], 1229782939106296900, 723401728347080712, 1374463284883508300, 3)

def group23_0States : List Position := (readCodes 2 0x243340).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0x5f5f5f5f4c4c4c4c target 5 nodeState23 :=
  joinSelected (ps := (group23_0States ++ [])) (codes := (readCodes 18 0xa3f9cf9c0e3bab69c00069cf1c49c7977974dc29c78f78f2dc000)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 [] from True.intro))

def group22_1States : List Position := (readCodes 2 0xa54954).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 group22_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 10 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0x5f5f5f5f4c4c4c4c target 6 nodeState22 :=
  joinSelected (ps := (group22_0States ++ ([nodeState23] ++ (group22_1States ++ [])))) (codes := (readCodes 114 0xbab0a30a30009270a70000a30a3bab9279230000e40e369c0a369c69c0e469c0000a30a3000000f1cba70a30a37972ab7977970a3797ba72ab2a37970007974dcbab4dc4dc0004dc797bab7977970007974dc69c4dc4dc00049c79769c7970000a30a378f4b378f78f0a378f0004b34a378fbab78f2dcfbb2dc2dcbab2dc78ffbb78f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group22_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group22_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 5 [] from True.intro))))

def group18_2States : List Position := (readCodes 14 0xa65965b54754753553743543742542a32932961561).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_2 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group18_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2084], .cut 2 [2083], .cut 2 [2083], .cut 11 [36], .cut 4 [2084], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 2 [2083], .cut 5 [2052], .cut 5 [2052], .cut 1 [2084], .cut 1 [2084]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState18 :=
  joinSelected (ps := (group18_0States ++ ([nodeState19] ++ (group18_1States ++ ([nodeState20] ++ ([nodeState22] ++ (group18_2States ++ []))))))) (codes := (readCodes 153 0xbab823823000927827000823823bab92792369c86469ce3a823823e3a86482469c82369c000000bac797823797c7aa2b82bc7a823823797a2b7977970007974dcbab4dc4dc0004dc797bab7977970007974dc69c4dc4dc00049c79769c79778f82378fa7ac33833a7a82382378fc3378f78fbab78f2dcfbb2dc2dcbab2dc78ffbb78f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f0000000000000000a70000000000000000870000000000007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group18_0 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group18_1 (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group18_2 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro)))))))

def nodeState24 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x1313131300000000], 1085102592318504960, 1280068684, 1085102592520621068, 3)

def group24_0States : List Position := (readCodes 25 0x754b53753743643543443742642542442732532741641541441731531a21921960560940540).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group24_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 10 [], .cut 10 [], .cut 1 [3108], .cut 2 [3107], .cut 2 [3107], .cut 11 [1060], .cut 4 [3108], .cut 1 [3108], .cut 1 [], .cut 9 [], .cut 1 [], .cut 2 [3107], .cut 2 [3107], .cut 2 [], .cut 2 [3107], .cut 2 [], .cut 2 [3107], .cut 1 [3076], .cut 5 [], .cut 1 [4], .cut 3 [3108], .cut 5 [3076], .cut 5 [3076], .cut 10 []] (by decide +kernel)

def group24_1States : List Position := (readCodes 7 0xa65965b64a64964864b54).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_1 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group24_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [36], .cut 1 [], .cut 1 [3108], .cut 1 [3108], .cut 1 [], .cut 1 [3108], .cut 1 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0x5f5f5f5f4c4c4c4c target 7 nodeState24 :=
  joinSelected (ps := (group24_0States ++ (group24_1States ++ []))) (codes := (readCodes 168 0x87823087000927927000823823087927087000823823000927927000823823000927927000000bab69c86469ce3a823823e3a86482469c82369c0000000c769c00069ce3a000e3ae3a000e3a69c00069c797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a7970007977970007974dc69c4dc4dc00049c79769c79778f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f49748778f00078fa7a000a7aa7a000a7a78f00078f78f00078f2dc69c2dc2dc00029c78f69c78f78fba7787000797787000ba7ba778f79778f0000009070000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group24_0 (verified_append group24_1 (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 [] from True.intro)))

def nodeState25 : Position := ([0x4c4c4c4c, 0x5f5f00004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 1374463284883508300, 1280068684, 1374463283603439616, 1)

def group25_0States : List Position := (readCodes 19 0xf41e41d41c41f31731e31d31531c31f21e21a21d21921c21f50b50750).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 6 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 4 [], .cut 11 [], .cut 6 [1027], .cut 4 [], .cut 4 [], .cut 4 [], .cut 9 [1028], .cut 6 [1027], .cut 0 [], .cut 6 [1027]] (by decide +kernel)

def nodeState26 : Position := ([0x4c4c4c4c, 0x131300004c4c, 0x5f005f004c004c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 20972325325900, 104861626551372, 1374463284883508300, 0)

def nodeState27 : Position := ([0x4c4c4c4c, 0x5f135f004c4c4c, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 26761421535333452, 20972325325900, 26740530814386252, 1)

def group27_0States : List Position := (readCodes 2 0xb10810).map (stepNumber 0x5f5f5f5f4c4c4c4c nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0x5f5f5f5f4c4c4c4c target 4 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [67], .cut 2 [67]] (by decide +kernel)

def nodeState28 : Position := ([0x4c4c4c4c, 0x5f135f004c4c4c, 0xa5f1b5f084c4c4c, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 747346158141852748, 26761421535333452, 723401728347080712, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0x5f5f5f5f4c4c4c4c target 4 nodeState28 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x82308708792382369c69ce2b08769c087bab82309c09ce2b08709c087bab78769c9079076ba)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 3 [] from True.intro)

def nodeState29 : Position := ([0x4c4c4c4c, 0x5f135f004c4c4c, 0xa00080008000000, 0xf0f0f0f0c0c0c0c, 0x131313134c4c4c4c], 720584736606519296, 26761421535333452, 723401728347080712, 3)

def nodeState30 : Position := ([0x4c4c4c4c, 0x5f135f004c4c4c, 0xf0f0f0f0c0c0c0c, 0x11131313444c4c4c], 1230348096673434700, 720584736606519296, 1374463284883508300, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound30 : excluded 0x5f5f5f5f4c4c4c4c target 3 nodeState30 :=
  joinSelected (ps := []) (codes := (readCodes 12 0x69c08708779c09c78778769c69c907907e1c)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 2 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound29 : excluded 0x5f5f5f5f4c4c4c4c target 4 nodeState29 :=
  joinSelected (ps := ([nodeState30] ++ [])) (codes := (readCodes 22 0x82308708792300069c69c82379c823787787e23087ba308768709c907e1c69c907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 3 [nodeState30] from ⟨nodeBound30, True.intro⟩) (show verifiedNodes 0x5f5f5f5f4c4c4c4c target 3 [] from True.intro))

end Rows5f5f5f5f4c4c4c4ch9

end SixInput128114
