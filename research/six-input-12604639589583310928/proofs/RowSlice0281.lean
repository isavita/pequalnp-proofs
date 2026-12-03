import RowSlice0280

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1_8States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_8 : verifiedNodes 0xffffffffcccccccc target 8 group1_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133], .cut 1 [133], .cut 40 [133], .cut 1 [133], .cut 41 [133]] (by decide +kernel)

def nodeState288 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group288_0States : List Position := (readCodes 9 0xa70670270970570170870470070).map (stepNumber 0xffffffffcccccccc nodeState288)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group288_0 : verifiedNodes 0xffffffffcccccccc target 7 group288_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133], .cut 15 [133], .cut 106 [133], .cut 15 [1027], .cut 106 [133], .cut 15 [1027], .cut 36 [128], .cut 15 [133], .cut 15 [1027]] (by decide +kernel)

def nodeState289 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc0000], 6196766167144333312, 52428, 6196766167144350924, 3)

def nodeState290 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444, 0x55ff55ff44cc0000], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group290_0States : List Position := (readCodes 2 0x62261).map (stepNumber 0xffffffffcccccccc nodeState290)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group290_0 : verifiedNodes 0xffffffffcccccccc target 5 group290_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1094], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound290 : excluded 0xffffffffcccccccc target 6 nodeState290 :=
  joinSelected (ps := (group290_0States ++ [])) (codes := (readCodes 69 0x1c769c9261c7a6c823823a6c1c78231c78630874974970874980870870c78230870879234dc7977970001c73c71c71cf823797797a2308708f0872872dc00078f78f1c729c1c72dc8232dc2dcc230874970874970dc797ba77973eed179079071c7d171c7d182ec)) (by decide) (by decide) (by decide +kernel) (verified_append group290_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group289_0States : List Position := (readCodes 25 0x862462062b52852a42942a32932761a61661261961561461a51951a21921760660560460940).map (stepNumber 0xffffffffcccccccc nodeState289)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group289_0 : verifiedNodes 0xffffffffcccccccc target 6 group289_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 1059, 3073], .cut 0 [], .cut 56 [1029], .cut 0 [], .cut 56 [3077], .cut 83 [133, 3104], .cut 3 [133, 1060, 3073], .cut 96 [133, 1056], .cut 15 [133, 1060, 3073], .cut 36 [3205], .cut 56 [1028], .cut 96 [133, 1056], .cut 36 [133], .cut 36 [133], .cut 2 [1027, 3077], .cut 56 [3076], .cut 77 [133], .cut 8 [133, 1060, 3073], .cut 1 [133, 1060, 3073], .cut 40 [133, 1060, 3073], .cut 41 [133, 1060, 3073], .cut 106 [133], .cut 3 [], .cut 3 [], .cut 3 [133, 1060, 3073]] (by decide +kernel)

def group289_1States : List Position := (readCodes 3 0x762662562).map (stepNumber 0xffffffffcccccccc nodeState289)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group289_1 : verifiedNodes 0xffffffffcccccccc target 6 group289_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1060, 3073], .cut 3 [], .cut 4 [3075]] (by decide +kernel)

def nodeState291 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044000000, 0x5555555544444444, 0x55ff55ff44cc0000], 6124988952853086208, 71777214291247308, 6196766167144333312, 3)

def group291_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState291)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group291_0 : verifiedNodes 0xffffffffcccccccc target 5 group291_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound291 : excluded 0xffffffffcccccccc target 6 nodeState291 :=
  joinSelected (ps := (group291_0States ++ [])) (codes := (readCodes 42 0x1c749c9261c700079886c4dc8234dc8241c78231c782379782b7970874974970874980870870c7087697ba30870878668230870dc797ba7797797ba7797f97)) (by decide) (by decide) (by decide +kernel) (verified_append group291_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group289_2States : List Position := (readCodes 1 0x553).map (stepNumber 0xffffffffcccccccc nodeState289)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group289_2 : verifiedNodes 0xffffffffcccccccc target 6 group289_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 3108, 1025]] (by decide +kernel)

def nodeState292 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc0000], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound292 : excluded 0xffffffffcccccccc target 6 nodeState292 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x1c769c9261c7a2c69c82369c8231c79261c769c498498a6e0871c73c71c71cf1c79361c729c1c79261c7926)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group289_3States : List Position := (readCodes 3 0x663563463).map (stepNumber 0xffffffffcccccccc nodeState289)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group289_3 : verifiedNodes 0xffffffffcccccccc target 6 group289_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 127 [2], .cut 128 [133], .cut 127 [2050]] (by decide +kernel)

def nodeState293 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50f050f040c00000, 0x5555555544444444], 5832250510253490176, 1085102592520621068, 6196766167144333312, 3)

def group293_0States : List Position := (readCodes 2 0x251250).map (stepNumber 0xffffffffcccccccc nodeState293)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group293_0 : verifiedNodes 0xffffffffcccccccc target 5 group293_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 2 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound293 : excluded 0xffffffffcccccccc target 6 nodeState293 :=
  joinSelected (ps := (group293_0States ++ [])) (codes := (readCodes 25 0x7a01c79261c78241c78231c78239279278234974dc7977974dc2dc00078f78f0a3000b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group293_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group289_4States : List Position := (readCodes 8 0x765665565465764664564464).map (stepNumber 0xffffffffcccccccc nodeState289)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group289_4 : verifiedNodes 0xffffffffcccccccc target 6 group289_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [133, 1060, 3073], .cut 1 [], .cut 16 [100, 1059, 3073], .cut 56 [133, 3104], .cut 3 [1027], .cut 34 [5], .cut 3 [2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound289 : excluded 0xffffffffcccccccc target 7 nodeState289 :=
  joinSelected (ps := ([nodeState290] ++ (group289_0States ++ (group289_1States ++ ([nodeState291] ++ (group289_2States ++ ([nodeState292] ++ (group289_3States ++ ([nodeState293] ++ (group289_4States ++ [])))))))))) (codes := (readCodes 243 0x1c70001c792600069c9260009261c70001c7a6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c70870000874970004974970004970870000874d80004980871c70870870000874d81c70c70878230878669278668668238230879270870000004dc7970007977970007970000000000001c71c77973cf3c77971c71c70003cf1cf797823797000a2b82b000823823797a2b79779708708700028f08f00008708779728f2872dc0002dc00000000000000078f2dc00078f2dc1c71c7000d3629c0001c71c72dcd362dc2dc8232dca7ac33833a7a8238232dcc332dc3e00870872dc4974972dc0870873e04974972dcba70dc000797797000ba7ba72dc7977972ec0002ec4b30004b34b3000b8f2ec000b8f2ec1c71c74b39269264b31c71c72ec926926000000d173f00870872ec8668662ec0870873f08668662ec7977974b3ba7f974b37977972ecba7ba74b32dc2dc2eca7a2ec2ec2dc2dc4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState290] from ⟨nodeBound290, True.intro⟩) (verified_append group289_0 (verified_append group289_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState291] from ⟨nodeBound291, True.intro⟩) (verified_append group289_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState292] from ⟨nodeBound292, True.intro⟩) (verified_append group289_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState293] from ⟨nodeBound293, True.intro⟩) (verified_append group289_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def group288_1States : List Position := (readCodes 23 0x564b73773b63663772a72672272972572172472b71771371671571871471071b70770).map (stepNumber 0xffffffffcccccccc nodeState288)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group288_1 : verifiedNodes 0xffffffffcccccccc target 7 group288_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [1027], .cut 106 [133], .cut 37 [], .cut 37 [], .cut 106 [133], .cut 36 [133], .cut 35 [133], .cut 36 [133], .cut 36 [133], .cut 106 [133], .cut 3 [133, 37], .cut 45 [133], .cut 45 [133], .cut 96 [133], .cut 3 [133, 2085], .cut 3 [133, 2085], .cut 15 [133, 1060], .cut 108 [133], .cut 56 [133], .cut 106 [133], .cut 1 [133, 3108], .cut 106 [133], .cut 27 [133, 3108]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
