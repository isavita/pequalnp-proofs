import RowSlice0137

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffff00ffcccc00cch9
def nodeState6 : Position := ([0xcccc00cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x505000f0404000c0, 0x5555005544440044], 5787126553041174720, 1085086099846201356, 6148821962606248140, 3)

def group6_0States : List Position := (readCodes 10 0xa54954743543942542641441640440).map (stepNumber 0xffff00ffcccc00cc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [], .cut 0 [1026], .cut 9 [], .cut 5 [1027, 3074], .cut 5 [1027, 3074], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffff00ffcccc00cc target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 63 0x1d81c71c700069c69c0001c71c71d869c1d88649268248231c71c78239268238641c71c78230008239271d81d89270009278231d81d80000000870dc1d81d87870007877871d87870dc0000dc0a31d81d81e80001e81e81d81d80a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group4_3States : List Position := (readCodes 14 0xf54b54754f53753e53d53553c53f43e43d43c43f52).map (stepNumber 0xffff00ffcccc00cc nodeState4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group4_3 : verifiedNodes 0xffff00ffcccc00cc target 6 group4_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 5 [1027], .cut 0 [], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound4 : excluded 0xffff00ffcccc00cc target 7 nodeState4 :=
  joinSelected (ps := (group4_0States ++ (group4_1States ++ ([nodeState5] ++ (group4_2States ++ ([nodeState6] ++ (group4_3States ++ []))))))) (codes := (readCodes 164 0x69c000c740008740008231d81d8000823000823000c741d81d80008649268240008231c71c70008239268230008641c71c70004d80000d80000871d80870000870000870004d81d81d80004d80004d80000871c70870000870000870004d81c70c70000878230870008669278660008668238230000879270870004dc1d81d80007870007870007871d87870004dc0004dc0004dc1c71c70007870007870007871c71c70004dc0004dc000787823787000c7ae3bc7a000c7a823823000787e3b7870007870870870004dcfbb4dc0004dc087087000787fbb6870004f41d81d80000a30000a30000a31d81d80004f40004e4)) (by decide) (by decide) (by decide +kernel) (verified_append group4_0 (verified_append group4_1 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group4_2 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group4_3 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro)))))))

def group0_2States : List Position := (readCodes 6 0xd32c32f51e51a51d51).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 0 [], .cut 0 [], .cut 0 [], .cut 12 [], .cut 7 []] (by decide +kernel)

def nodeState7 : Position := ([0xcccc00cc, 0xff000000cc, 0xf000f000c000c0, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 67555025215291584, 71777214291247308, 1085086099846201356, 2)

def group7_0States : List Position := (readCodes 25 0x743b62a62962862b52a52952852942542b32732b21721321621521821421021720620520420).map (stepNumber 0xffff00ffcccc00cc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 0 [], .cut 0 [2115], .cut 0 [2115], .cut 0 [], .cut 7 [], .cut 0 [2115], .cut 7 [], .cut 12 [], .cut 0 [67], .cut 7 [], .cut 0 [1091], .cut 5 [], .cut 5 [2082], .cut 5 [2082], .cut 5 [], .cut 13 [], .cut 9 [], .cut 9 [], .cut 13 [], .cut 7 []] (by decide +kernel)

def group7_1States : List Position := (readCodes 2 0x963b43).map (stepNumber 0xffff00ffcccc00cc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group7_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 7 []] (by decide +kernel)

def nodeState8 : Position := ([0xcccc00cc, 0xff000000cc, 0xaa00aa00880088, 0xf000f000c000c0, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 47851476194164872, 71777214291247308, 6148821232461807684, 2)

def group8_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffff00ffcccc00cc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffff00ffcccc00cc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 33 0x86449c82349c49c4a049c79c8239278239271c74dc8238644dc4e04dc4dcfb34dc7970007970dc1d81d84dc4dc0e44dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group7_2States : List Position := (readCodes 4 0xb64864a54954).map (stepNumber 0xffff00ffcccc00cc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_2 : verifiedNodes 0xffff00ffcccc00cc target 6 group7_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2082], .cut 5 [2082], .cut 8 [2082], .cut 13 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffff00ffcccc00cc target 7 nodeState7 :=
  joinSelected (ps := (group7_0States ++ (group7_1States ++ ([nodeState8] ++ (group7_2States ++ []))))) (codes := (readCodes 117 0x8649268248231c71c78239268238641c71c700069c69cfbb1c71c7fbb69c69c0001c71c7fbb823823000927927000823823fbb9279274dc1c71c700069c49c0001c71c74dc69c4dc4dc8234dcc7ae3bc7ac7a8238234dce3b4dc0000004e00001c71c700069c69c0001c71c700069c69c0009279270008238230009279270008238230000000870000007970000000001d80001d81d80001d80000000000a30000a31e80001e81e80001e80a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (verified_append group7_1 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (verified_append group7_2 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro)))))

def group0_3States : List Position := (readCodes 5 0xf42e42d42c42f32).map (stepNumber 0xffff00ffcccc00cc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xffff00ffcccc00cc target 7 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 []] (by decide +kernel)

def nodeState9 : Position := ([0xcccc00cc, 0xff000000cc, 0x55005500440044, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0x3333003300000000, 0x5555005544440044], 23925738097082436, 71777214291247308, 6148821232461807684, 0)

def group9_0States : List Position := (readCodes 15 0x842b32732721a21621221921521121421720620520420).map (stepNumber 0xffff00ffcccc00cc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffff00ffcccc00cc target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 3 [], .cut 2 [], .cut 3 [], .cut 0 [], .cut 7 [], .cut 0 [3], .cut 7 [], .cut 0 [], .cut 0 [], .cut 0 [3], .cut 0 [3], .cut 11 [], .cut 0 [2051], .cut 8 []] (by decide +kernel)

def nodeState10 : Position := ([0xcccc00cc, 0xff000000cc, 0xff00ff00cc00cc, 0xf0f000f0c0c000c, 0xf5f005f0c4c004c, 0x3333003300000000, 0x5555005544440044], 1107604441584631884, 23925738097082436, 1085086099846201356, 1)

def group10_0States : List Position := (readCodes 5 0x254054042241141).map (stepNumber 0xffff00ffcccc00cc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffff00ffcccc00cc target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 0 [], .cut 9 [], .cut 5 [], .cut 14 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffff00ffcccc00cc target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ [])) (codes := (readCodes 45 0x82469c82369c1c71c769c7a082300082300069c0870870c70878278230874d849c49c7987984dcc7a8234dc7977974dc0000874dc0876971d80000001d81e80a30a31e8)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (show verifiedNodes 0xffff00ffcccc00cc target 5 [] from True.intro))

def group9_1States : List Position := (readCodes 12 0x763a63963563b62762b52a52952852b42a42).map (stepNumber 0xffff00ffcccc00cc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xffff00ffcccc00cc target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 8 [], .cut 5 [], .cut 5 [2], .cut 5 [2], .cut 5 [], .cut 7 [], .cut 0 [3075], .cut 7 [], .cut 7 [], .cut 11 [], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound9 : excluded 0xffff00ffcccc00cc target 7 nodeState9 :=
  joinSelected (ps := (group9_0States ++ ([nodeState10] ++ (group9_1States ++ [])))) (codes := (readCodes 99 0x864e3a86482369c69c823e3a82386469c69c4d869c4d80877a008708769c0874d87a04d80878230878669278668668238230879270874dc0004dc00069c69c0000007980000001c70008238230008648640008238230008648640000870870004d84d80000870870004d84d80000007971d80001d80000000000000000001d80001d80e40000e40a30000a30a30000a30e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group9_0 (verified_append (show verifiedNodes 0xffff00ffcccc00cc target 6 [nodeState10] from ⟨nodeBound10, True.intro⟩) (verified_append group9_1 (show verifiedNodes 0xffff00ffcccc00cc target 6 [] from True.intro))))

end Rowsffff00ffcccc00cch9

end SixInput128114
