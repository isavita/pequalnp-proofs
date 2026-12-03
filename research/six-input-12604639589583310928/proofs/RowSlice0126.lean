import RowSlice0125

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cccc4444h9
def group0_1States : List Position := (readCodes 1 0xe30).map (stepNumber 0xffff5555cccc4444 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_1 : verifiedNodes 0xffff5555cccc4444 target 7 group0_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 []] (by decide +kernel)

def nodeState7 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f050500000000, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444], 1085091554252554240, 3435938884, 1085091554454668292, 3)

def group7_0States : List Position := (readCodes 6 0xb60860950550930530).map (stepNumber 0xffff5555cccc4444 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffff5555cccc4444 target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1093], .cut 5 [], .cut 4 [], .cut 8 [3108], .cut 12 [3141], .cut 1 [3108]] (by decide +kernel)

def nodeState8 : Position := ([0xcccc4444, 0xff005500cc0044, 0xff555500cc4444, 0xf0f050500000000, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444], 71869942635185220, 93823560598596, 71776484146806852, 1)

def group8_0States : List Position := (readCodes 6 0x242232132231131020).map (stepNumber 0xffff5555cccc4444 nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffff5555cccc4444 target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [133, 3174], .cut 11 [], .cut 2 [2115, 1157], .cut 1 [2115], .cut 7 [], .cut 6 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffff5555cccc4444 target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 58 0x83469c82369c0980870874c7087927823087e3a69ce3a69c823927823927bab29c78f78f69c78fa3b82378f08700008768f78f00000078f93669cba769c82382b823a2308708f087287ba7000000ba778778fb8f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group7_1States : List Position := (readCodes 25 0xb53a53953853b43743732632532432b61761a51951a41941731a31631231931531131431a21).map (stepNumber 0xffff5555cccc4444 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_1 : verifiedNodes 0xffff5555cccc4444 target 6 group7_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3108], .cut 1 [3108], .cut 1 [], .cut 1 [], .cut 1 [3108], .cut 0 [], .cut 0 [], .cut 0 [3140], .cut 1 [], .cut 6 [1060], .cut 0 [3140], .cut 8 [3108], .cut 8 [3108], .cut 0 [3140], .cut 9 [3108], .cut 2 [67], .cut 11 [], .cut 2 [2115], .cut 3 [3108], .cut 4 [], .cut 2 [69], .cut 2 [34], .cut 8 [3108], .cut 8 [3108], .cut 2 [3106]] (by decide +kernel)

def group7_2States : List Position := (readCodes 6 0xa54954b63a63963863).map (stepNumber 0xffff5555cccc4444 nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_2 : verifiedNodes 0xffff5555cccc4444 target 6 group7_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3108], .cut 12 [1026], .cut 12 [2050], .cut 13 [], .cut 8 [3108], .cut 8 [3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffff5555cccc4444 target 7 nodeState7 :=
  joinSelected (ps := (group7_0States ++ ([nodeState8] ++ (group7_1States ++ (group7_2States ++ []))))) (codes := (readCodes 180 0xc74d36c3482369c69c823d36823c7469c69c4d869c4980877a008708769c0874d87a04d7087823087000927927000823823087927087000e3ae3a00069c69c000e3ae3a00069c69c000823823000927927000823823000927927000000bab4dcd3649c79769c797797d367974dc69c798797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a79700079700000029c78f82378f000c3383300082382378fc3378f78f08708700049709700008708778f49748778f00078f00000000000000000078f00078f78fba7787000797787000ba7ba778f79778f00069c69cb8fd36b8fb8f69cb8f000d36fa00000009070000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group7_1 (verified_append group7_2 (show verifiedNodes 0xffff5555cccc4444 target 6 [] from True.intro)))))

def nodeState9 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x33331111cccc4444, 0x5555555544444444], 3689311287894623300, 3435938884, 3689311284458684416, 1)

def group9_0States : List Position := (readCodes 10 0xc21f50b50e50d50c50850f40b40740).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffff5555cccc4444 target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [1061], .cut 2 [1061], .cut 12 [1061], .cut 12 [1061], .cut 12 [1061], .cut 12 [1061], .cut 1 [], .cut 1 [], .cut 8 []] (by decide +kernel)

def nodeState10 : Position := ([0xcccc4444, 0xff005500cc0044, 0xff555500cc4444, 0xf0f05050c0c0404, 0x33331111cccc4444, 0x5555555544444444], 71869942635185220, 93823560598596, 71776484146806852, 1)

def group10_0States : List Position := (readCodes 7 0xb21721b20620820420020).map (stepNumber 0xffff5555cccc4444 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffff5555cccc4444 target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [133, 1094], .cut 2 [133, 1094], .cut 14 [1027], .cut 2 [2181, 1094], .cut 1 [2115], .cut 2 [2148, 1094], .cut 8 [1091]] (by decide +kernel)

def nodeState11 : Position := ([0xcccc4444, 0xff555500cc4444, 0xf0f05050c0c0404, 0xfff05550ccc0444, 0x33331111cccc4444, 0x5555555544444444], 1152645892475192388, 71776484146806852, 1085091554454668292, 1)

def group11_0States : List Position := (readCodes 1 0x243).map (stepNumber 0xffff5555cccc4444 nodeState11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group11_0 : verifiedNodes 0xffff5555cccc4444 target 4 group11_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1122, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound11 : excluded 0xffff5555cccc4444 target 5 nodeState11 :=
  joinSelected (ps := (group11_0States ++ [])) (codes := (readCodes 41 0x69c82369cc6369c7a069c7a0823000823b270980870874c782308708792308f09c78f78f4dc82378f78fe237877874dc78f0874dc087687b0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group11_0 (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro))

def group10_1States : List Position := (readCodes 7 0xa32932b51851a41941a31).map (stepNumber 0xffff5555cccc4444 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_1 : verifiedNodes 0xffff5555cccc4444 target 5 group10_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [], .cut 3 [1122], .cut 3 [1122], .cut 16 [1091], .cut 14 [1027], .cut 14 [1027], .cut 6 []] (by decide +kernel)

def nodeState12 : Position := ([0xcccc4444, 0x33111100cc4444, 0xff005500cc0044, 0xf0f05050c0c0404, 0x33331111cccc4444, 0x5555555544444444], 14373988537746500, 71869942635185220, 3689311287894623300, 0)

def group12_0States : List Position := (readCodes 2 0x121010).map (stepNumber 0xffff5555cccc4444 nodeState12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group12_0 : verifiedNodes 0xffff5555cccc4444 target 4 group12_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [133, 1094], .cut 3 [1122, 160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound12 : excluded 0xffff5555cccc4444 target 5 nodeState12 :=
  joinSelected (ps := (group12_0States ++ [])) (codes := (readCodes 29 0x69ce2b69cbbe0980870874c7bab087087bab29c78f78f69c823087bab08768f78778700078f78f907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group12_0 (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro))

def group10_2States : List Position := (readCodes 3 0xb52852b42).map (stepNumber 0xffff5555cccc4444 nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_2 : verifiedNodes 0xffff5555cccc4444 target 5 group10_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2115], .cut 16 [], .cut 14 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffff5555cccc4444 target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ ([nodeState11] ++ (group10_1States ++ ([nodeState12] ++ (group10_2States ++ [])))))) (codes := (readCodes 123 0xc7469c69c823fc082382369c69cc74fc0c634d869c0980877a008708769c0874d87a04c7bab823823087927087087823087bab92792300093629c78f69c78f78f93678f00069c69c00082382378fe3b78f78f82378f000e3be2b78f087087000fbbfab00008708778ffbb68f000936936ba769c69cba7936ba700069c69cba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f28700000078700078f78f90700090790778f907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState11] from ⟨nodeBound11, True.intro⟩) (verified_append group10_1 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState12] from ⟨nodeBound12, True.intro⟩) (verified_append group10_2 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))))))

def group9_1States : List Position := (readCodes 20 0xc32f51b51751f41b41e41d41c41841f31e31a31d31931c31f21e21a21d21).map (stepNumber 0xffff5555cccc4444 nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xffff5555cccc4444 target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1060], .cut 8 [], .cut 8 [], .cut 8 [], .cut 0 [1060], .cut 6 [], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 0 [1060], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 [1060], .cut 9 [], .cut 0 [1060], .cut 15 []] (by decide +kernel)

end Rowsffff5555cccc4444h9

end SixInput128114
