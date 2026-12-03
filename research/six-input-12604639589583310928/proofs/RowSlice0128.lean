import RowSlice0127

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff5555cccc4444h9
def group0_2States : List Position := (readCodes 7 0xc21f50e50d50c50d40940).map (stepNumber 0xffff5555cccc4444 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffff5555cccc4444 target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [], .cut 12 [], .cut 12 [], .cut 12 [], .cut 1 [], .cut 8 []] (by decide +kernel)

def nodeState19 : Position := ([0xcccc4444, 0xff005500cc0044, 0xff555500cc4444, 0xf0f05050c0c0404, 0x3333111100000000, 0x5555555544444444], 71869942635185220, 93823560598596, 71776484146806852, 1)

def group19_0States : List Position := (readCodes 10 0xc31f21b21721f20e20620d20c20420).map (stepNumber 0xffff5555cccc4444 nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xffff5555cccc4444 target 6 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [133], .cut 14 [], .cut 1 [2115], .cut 2 [2181], .cut 1 [2115], .cut 1 [2115], .cut 2 [2148], .cut 8 [1091], .cut 8 [1091], .cut 15 []] (by decide +kernel)

def nodeState20 : Position := ([0xcccc4444, 0xff555500cc4444, 0xf0f05050c0c0404, 0xfff05550ccc0444, 0x3333111100000000, 0x5555555544444444], 1152645892475192388, 71776484146806852, 1085091554454668292, 1)

def group20_0States : List Position := (readCodes 10 0x943443b32732631431621421730530).map (stepNumber 0xffff5555cccc4444 nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xffff5555cccc4444 target 5 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1122, 1093], .cut 3 [1122, 3141], .cut 14 [1058], .cut 14 [1058], .cut 0 [], .cut 8 [2083, 1124], .cut 2 [2115, 1157], .cut 15 [], .cut 8 [1091, 1091], .cut 8 [1091, 1091]] (by decide +kernel)

def nodeState21 : Position := ([0xcccc4444, 0xff555500cc4444, 0xccc04440ccc0444, 0xf0f05050c0c0404, 0x5555555544444444], 922116714023093316, 1152645892475192388, 3689311284458684416, 2)

def group21_0States : List Position := (readCodes 2 0x720520).map (stepNumber 0xffff5555cccc4444 nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_0 : verifiedNodes 0xffff5555cccc4444 target 4 group21_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1122, 1093], .cut 3 [1122, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xffff5555cccc4444 target 5 nodeState21 :=
  joinSelected (ps := (group21_0States ++ [])) (codes := (readCodes 48 0xc7469c69c8237a07a082369c69cc747a07a0927087087823c7608f823087087927c7682778f8237874dce3b7874dc8234dc78fe3b78f90f0009070a38239070a30000a390f82390f)) (by decide) (by decide) (by decide +kernel) (verified_append group21_0 (show verifiedNodes 0xffff5555cccc4444 target 4 [] from True.intro))

def group20_1States : List Position := (readCodes 4 0xb53853a43643).map (stepNumber 0xffff5555cccc4444 nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_1 : verifiedNodes 0xffff5555cccc4444 target 5 group20_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [], .cut 8 [1091, 1091], .cut 14 [1058], .cut 10 [1091, 1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xffff5555cccc4444 target 6 nodeState20 :=
  joinSelected (ps := (group20_0States ++ ([nodeState21] ++ (group20_1States ++ [])))) (codes := (readCodes 123 0xc7493683482369c69c823936823c7469c69c00069c69cba77a07a0ba769c69c0007a07a0ba7823823000000000000823823ba7000b274d869c0980877a008708769c0874d87a04c7087823087c76927827c7682382308792708700000008f4dc93609c78f69c78f78f93678f4dc69c4dc78f82378fc7ae3bc7ac7a82382378fe3b78f78fba77874dc0007874dcba74dc78f00078f78f0870874dc0004dc4dc08708778f000687b8f000b870a3ba7b870a30000a3b8fba7b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group20_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 5 [nodeState21] from ⟨nodeBound21, True.intro⟩) (verified_append group20_1 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))))

def group19_1States : List Position := (readCodes 25 0xd42942c42f32e32a32d32932c32f51b51e51d51c51851f41e41a41d41941c41f31e31a31d31).map (stepNumber 0xffff5555cccc4444 nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_1 : verifiedNodes 0xffff5555cccc4444 target 6 group19_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [], .cut 15 [], .cut 15 [], .cut 15 [], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 16 [1091], .cut 16 [1091], .cut 18 [1058], .cut 18 [1058], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 14 [], .cut 6 [], .cut 14 [], .cut 14 [], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091]] (by decide +kernel)

def group19_2States : List Position := (readCodes 21 0xf54e54d54c54f53e53d53c53f43e43d43c43f52b52e52d52c52852f42e42a42).map (stepNumber 0xffff5555cccc4444 nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_2 : verifiedNodes 0xffff5555cccc4444 target 6 group19_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 16 [], .cut 14 [], .cut 18 [1058], .cut 18 [1058], .cut 14 [], .cut 14 [], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 14 [], .cut 10 [1091], .cut 10 [1091], .cut 10 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091], .cut 8 [1091]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xffff5555cccc4444 target 7 nodeState19 :=
  joinSelected (ps := (group19_0States ++ ([nodeState20] ++ (group19_1States ++ (group19_2States ++ []))))) (codes := (readCodes 164 0xc7493683400082369c69c000823936823000c7469c69c0004d869c0980000877a008700008769c0870004d87a04c7000087823087000c76927827000c7682382300008792708700000093629c00078f69c78f00078f93678f00000069c69c00078f82378f000000e3ba3b00000082382300078fe3b78f00078f087087000000fbbfab00000008708700078ffbb68f000000936936000ba769c69c000ba7936ba700000069c69c000ba7823823000000a2b82b000000823823000ba7a2ba23000ba708708700000028f08f000000087087000ba728f2870000000007870006bb78f78f000b8f000b8f000b8f78f78f0006bb0006ab)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState20] from ⟨nodeBound20, True.intro⟩) (verified_append group19_1 (verified_append group19_2 (show verifiedNodes 0xffff5555cccc4444 target 6 [] from True.intro)))))

def group0_3States : List Position := (readCodes 20 0xc32f51b51751f41e41a41d41941c41f31e31a31d31931c31f21e21a21d21).map (stepNumber 0xffff5555cccc4444 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffff5555cccc4444 target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 0 [], .cut 6 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 8 [], .cut 0 [], .cut 9 [], .cut 0 [], .cut 15 []] (by decide +kernel)

def nodeState22 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xf0f05050c0c0404, 0xfff05550ccc0444, 0x3333111100000000, 0x5555555544444444], 1152645892475192388, 71776484146806852, 1085091554454668292, 1)

def group22_0States : List Position := (readCodes 24 0x954854454054b43743a62962b42742b32632741a41641241941541141441740640540440).map (stepNumber 0xffff5555cccc4444 nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_0 : verifiedNodes 0xffff5555cccc4444 target 6 group22_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [69], .cut 3 [1060], .cut 2 [2117], .cut 3 [3108], .cut 8 [35], .cut 14 [], .cut 0 [1091], .cut 21 [], .cut 8 [2083], .cut 8 [2083], .cut 0 [1091], .cut 0 [1091], .cut 15 [], .cut 17 [], .cut 2 [3139], .cut 17 [], .cut 18 [1025], .cut 18 [1025], .cut 2 [2115], .cut 15 [], .cut 8 [], .cut 8 [1058], .cut 8 [], .cut 8 [1058]] (by decide +kernel)

def nodeState23 : Position := ([0xcccc4444, 0x555500004444, 0xff005500cc0044, 0xccc04440ccc0444, 0xf0f05050c0c0404, 0x5555555544444444], 922116714023093316, 1152645892475192388, 3689311284458684416, 2)

def group23_0States : List Position := (readCodes 4 0xa31931730530).map (stepNumber 0xffff5555cccc4444 nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xffff5555cccc4444 target 5 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [1060], .cut 3 [3108], .cut 21 [2082], .cut 0 [1091, 2112]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xffff5555cccc4444 target 6 nodeState23 :=
  joinSelected (ps := (group23_0States ++ [])) (codes := (readCodes 60 0xc7469c69c8237a07a082369c69cc747a07a0927087087823c7628f823087087927c76827c7a8237974dca2b7974dc8234dcc7aa2b82b78f82378f000c33c2300082382378fc3378fb0f0009070a38239070a30000a3b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (show verifiedNodes 0xffff5555cccc4444 target 5 [] from True.intro))

def group22_1States : List Position := (readCodes 7 0xb64a64964864b54a54654).map (stepNumber 0xffff5555cccc4444 nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_1 : verifiedNodes 0xffff5555cccc4444 target 6 group22_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 20 [], .cut 8 [1058], .cut 8 [], .cut 21 [], .cut 10 [], .cut 10 [], .cut 10 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xffff5555cccc4444 target 7 nodeState22 :=
  joinSelected (ps := (group22_0States ++ ([nodeState23] ++ (group22_1States ++ [])))) (codes := (readCodes 120 0xc74d36c3482369c69c823d36823c7469c69c00069c69c0007a07a000069c69c0007a07a00008238230000000000008238230000000004d869c4980877a008708769c0874d87a04d7087823087c76927827c7682382308792708700000028f4dcd3649c00069c49c000d36d364dc69c4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f00000000000000000078f00078fb8f000b8f0a30000a30a30000a3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group22_0 (verified_append (show verifiedNodes 0xffff5555cccc4444 target 6 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group22_1 (show verifiedNodes 0xffff5555cccc4444 target 6 [] from True.intro))))

end Rowsffff5555cccc4444h9

end SixInput128114
