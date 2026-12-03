import RowSlice0351

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group661_6States : List Position := (readCodes 5 0xc62f52e52d52c52).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_6 : verifiedNodes 0xffffffffcccccccc target 8 group661_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3141], .cut 1 [3141], .cut 40 [3141], .cut 1 [3141], .cut 41 [3141]] (by decide +kernel)

def nodeState686 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group686_0States : List Position := (readCodes 25 0x763363a63963563163863b53a53953853b43743b72772b62662771671571471770670570470).map (stepNumber 0xffffffffcccccccc nodeState686)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group686_0 : verifiedNodes 0xffffffffcccccccc target 7 group686_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [3141], .cut 36 [3141], .cut 134 [2051], .cut 36 [3141], .cut 3 [4, 3174], .cut 45 [3141], .cut 3 [2052, 3174], .cut 108 [3141], .cut 56 [3141], .cut 106 [3141], .cut 1 [3141, 3108], .cut 106 [3141], .cut 12 [1027], .cut 1 [69, 1060], .cut 1 [65, 1060], .cut 24 [3141, 1060], .cut 25 [3141, 1060], .cut 1 [2113, 1060], .cut 26 [1027], .cut 36 [2144], .cut 71 [1027], .cut 36 [2144], .cut 36 [2144], .cut 26 [1027], .cut 71 [1027]] (by decide +kernel)

def group686_1States : List Position := (readCodes 10 0xa73673273973573173873473073b63).map (stepNumber 0xffffffffcccccccc nodeState686)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group686_1 : verifiedNodes 0xffffffffcccccccc target 7 group686_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1027], .cut 36 [3141], .cut 36 [3141], .cut 71 [1027], .cut 36 [2144], .cut 71 [1027], .cut 36 [2144], .cut 36 [], .cut 36 [3141], .cut 36 [2144]] (by decide +kernel)

def nodeState687 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50f050f044cc44cc, 0x5555555544444444], 5832250510321403084, 1085102592318504960, 6196766167144350924, 3)

def group687_0States : List Position := (readCodes 24 0xb65a65965865754654554454753653553453752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState687)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group687_0 : verifiedNodes 0xffffffffcccccccc target 6 group687_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5], .cut 36 [3141], .cut 8 [2053], .cut 36 [1093], .cut 183 [4], .cut 131 [2052], .cut 183 [2052], .cut 131 [4], .cut 8 [], .cut 184 [3141, 3104], .cut 8 [], .cut 26 [3075], .cut 12 [], .cut 8 [1026], .cut 12 [], .cut 8 [3074], .cut 1 [2113], .cut 16 [3108, 1059, 3073], .cut 1 [65], .cut 24 [3141, 1060, 3073], .cut 56 [3141, 3104], .cut 8 [], .cut 8 [], .cut 36 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound687 : excluded 0xffffffffcccccccc target 7 nodeState687 :=
  joinSelected (ps := (group687_0States ++ [])) (codes := (readCodes 108 0x1c71c7000e3a3cf0001c71c7000e3ae3a8649268248231c71c78239268238641c71c78230008239270009279270009278230008234d8e3a4980871c7087087e3a0874d81c70c7a6e000a6e087000087087000087a6e000866087823087a6e927927a6e823823087927087c7a0004dc797000797797000797c7a000c7a2dc0002dc78f00078f78f00078f2dc0002dc2ec0000a3b8f000b8fb8f000b8f2ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group687_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group686_2States : List Position := (readCodes 20 0xb76776775675575475b74774374674574874474074764564a54954b73773).map (stepNumber 0xffffffffcccccccc nodeState686)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group686_2 : verifiedNodes 0xffffffffcccccccc target 7 group686_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 71 [1027], .cut 106 [3141], .cut 24 [3141, 1060], .cut 25 [3141, 1060], .cut 27 [3141, 3108], .cut 22 [1027], .cut 22 [98], .cut 22 [98], .cut 106 [3141], .cut 27 [3141], .cut 46 [3141], .cut 27 [3141], .cut 27 [3141], .cut 106 [3141], .cut 1 [3141], .cut 1 [3141, 1060], .cut 1 [3141], .cut 16 [3108, 1059], .cut 1 [2051, 3174], .cut 56 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound686 : excluded 0xffffffffcccccccc target 8 nodeState686 :=
  joinSelected (ps := (group686_0States ++ (group686_1States ++ ([nodeState687] ++ (group686_2States ++ []))))) (codes := (readCodes 135 0x3cfa6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c70000000000870000870870000870000000004d80004980871c70870870000874d81c70c70878230870009279270008238230879270870000000000000000000000000000000000000000000000001c71c70000000000001c71c70008238230009279270008238230009279270000008660000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc3f00003f0b8f000b8fb8f000b8f3f00003f0)) (by decide) (by decide) (by decide +kernel) (verified_append group686_0 (verified_append group686_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState687] from ⟨nodeBound687, True.intro⟩) (verified_append group686_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group661_7States : List Position := (readCodes 1 0xe62).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_7 : verifiedNodes 0xffffffffcccccccc target 8 group661_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3141]] (by decide +kernel)

def nodeState688 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group688_0States : List Position := (readCodes 25 0xa63663263963563163863463063b53a53953853b43743962562761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState688)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group688_0 : verifiedNodes 0xffffffffcccccccc target 7 group688_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 134 [3], .cut 9 [3141], .cut 112 [3141], .cut 9 [3141], .cut 3 [4, 3174], .cut 34 [3141], .cut 3 [2052, 3174], .cut 34 [3141], .cut 1 [3141, 1060], .cut 106 [3141], .cut 12 [3075], .cut 1 [69, 3108], .cut 1 [65, 3108], .cut 24 [3141, 3108], .cut 25 [3141, 3108], .cut 1 [2113, 3108], .cut 26 [], .cut 26 [3141], .cut 26 [3075], .cut 182 [], .cut 71 [3075], .cut 182 [], .cut 26 [3141], .cut 26 [3141], .cut 71 [3075]] (by decide +kernel)

def group688_1States : List Position := (readCodes 25 0xb76776765665565465774574764664564464a54954b73773373a73973573173873b63763363).map (stepNumber 0xffffffffcccccccc nodeState688)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group688_1 : verifiedNodes 0xffffffffcccccccc target 7 group688_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075], .cut 71 [3075], .cut 26 [3075], .cut 26 [3075], .cut 36 [1120], .cut 71 [3075], .cut 36 [1120], .cut 36 [1120], .cut 26 [3075], .cut 71 [3075], .cut 26 [3075], .cut 24 [3141, 3108], .cut 25 [3141, 3108], .cut 26 [3141], .cut 58 [3141], .cut 26 [3141], .cut 22 [3075], .cut 27 [3141, 1060], .cut 22 [3075], .cut 1 [3141], .cut 16 [3108, 3107], .cut 1 [3141], .cut 1 [3141, 3108], .cut 41 [3141], .cut 1 [3, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound688 : excluded 0xffffffffcccccccc target 8 nodeState688 :=
  joinSelected (ps := (group688_0States ++ (group688_1States ++ []))) (codes := (readCodes 129 0x3cf8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b8230008234d80004980871c70870870000874d81c70c708700008728f00028f28f00028f0870000870878230870009279270008238230879270870000000000001c71c70000000000001c71c70000000000000000000000000000000000000008238230009279270008238230009279270000008660000007971d80001d878f00078f78f00078f1d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group688_0 (verified_append group688_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))

def group661_8States : List Position := (readCodes 25 0xf54e54a54d54954c54f63b63e63a63d63963c63863f53b53e53a53d53953c53853f43b43743).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_8 : verifiedNodes 0xffffffffcccccccc target 8 group661_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 1 [69], .cut 12 [], .cut 1 [65], .cut 24 [3141], .cut 24 [3141], .cut 24 [3141], .cut 25 [3141], .cut 25 [3141], .cut 1 [2113], .cut 24 [3141], .cut 26 [], .cut 26 [3141], .cut 36 [], .cut 71 [], .cut 36 [], .cut 36 [3141], .cut 26 [], .cut 71 [], .cut 24 [3141], .cut 24 [3141], .cut 24 [3141], .cut 25 [3141], .cut 25 [3141], .cut 24 [3141]] (by decide +kernel)

def group661_9States : List Position := (readCodes 8 0xf65e65d65c65f64e64d64c64).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_9 : verifiedNodes 0xffffffffcccccccc target 8 group661_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3141], .cut 27 [3141], .cut 22 [], .cut 22 [], .cut 64 [3141], .cut 66 [3141], .cut 64 [3141], .cut 64 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound661 : excluded 0xffffffffcccccccc target 9 nodeState661 :=
  joinSelected (ps := (group661_0States ++ ([nodeState662] ++ (group661_1States ++ ([nodeState672] ++ (group661_2States ++ ([nodeState675] ++ (group661_3States ++ ([nodeState680] ++ (group661_4States ++ ([nodeState683] ++ (group661_5States ++ ([nodeState685] ++ (group661_6States ++ ([nodeState686] ++ (group661_7States ++ ([nodeState688] ++ (group661_8States ++ (group661_9States ++ []))))))))))))))))))) (codes := (readCodes 252 0x8649268240008231c71c70008239268230008641c71c70004d869c4980000871c708700008769c0870004d81c70c7000087823087000000927927000000823823000087927087000000e3ae3a0000001c71c7000000e3ae3a0000001c71c70000008238230000009279270000008238230000009279270000000008660004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f287000797000797000c7a000c7a000c7a000c7a0007970007970001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078f00078f000a7a000a7a000a7a000a7a00078f00078f00078fba77870001d87977870001d8ba71d800078f79778f0001e81c71c7000b8f926b8f000b8f1c71c70001e8926fa00000000009070000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group661_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState662] from ⟨nodeBound662, True.intro⟩) (verified_append group661_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState672] from ⟨nodeBound672, True.intro⟩) (verified_append group661_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState675] from ⟨nodeBound675, True.intro⟩) (verified_append group661_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState680] from ⟨nodeBound680, True.intro⟩) (verified_append group661_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState683] from ⟨nodeBound683, True.intro⟩) (verified_append group661_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState685] from ⟨nodeBound685, True.intro⟩) (verified_append group661_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState686] from ⟨nodeBound686, True.intro⟩) (verified_append group661_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState688] from ⟨nodeBound688, True.intro⟩) (verified_append group661_8 (verified_append group661_9 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
