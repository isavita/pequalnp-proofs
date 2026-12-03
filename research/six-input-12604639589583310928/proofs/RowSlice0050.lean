import RowSlice0049

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound54 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState54 :=
  joinSelected (ps := (group54_0States ++ (group54_1States ++ (group54_2States ++ (group54_3States ++ ([nodeState55] ++ (group54_4States ++ []))))))) (codes := (readCodes 232 0xc749269260009271c71c7000927926926000c741c71c7000c7669c69c000fbb1c71c7000fbb69c69c000c761c71c7000fbbc33c33000c76927927000c76c33c33000fbb9279270004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b797000797c767970004dcfbb4dc0004dcc764dc000797fbb7970001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f92778f000000c33c3300000092792700078fc3378f000000000c6600078fba77870001d87977870001d8ba71d800078f79778f0004f41c71c70004b39269260004b31c71c70004f49269260000000000000000000004b70000001c71c700000069c69c0000001c71c700000069c69c0000000000000000000004970000007977970000004dc4dc0000007977970000004dc4dc00000078f78f00000000000000000078f78f000000000000000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group54_0 (verified_append group54_1 (verified_append group54_2 (verified_append group54_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState55] from ⟨nodeBound55, True.intro⟩) (verified_append group54_4 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro)))))))

def group0_2States : List Position := (readCodes 1 0xf30).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 []] (by decide +kernel)

def nodeState56 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5555505044444040], 3689345505899102400, 3435970752, 3689345502463131648, 1)

def group56_0States : List Position := (readCodes 8 0xc21f50e50d50c50f40b40740).map (stepNumber 0xfffff0f0ccccc0c0 nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group56_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 2 [], .cut 8 [1061], .cut 2 [], .cut 5 []] (by decide +kernel)

def nodeState57 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xfff0f000ccc0c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5555505044444040], 72041032657453248, 264913582866624, 71777149866737856, 1)

def group57_0States : List Position := (readCodes 25 0x862a52952a42942b32732a61961b51851941541b31731b21621b30730330630530830430030).map (stepNumber 0xfffff0f0ccccc0c0 nodeState57)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group57_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group57_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [1061], .cut 2 [1091], .cut 28 [], .cut 1 [1124], .cut 2 [1091], .cut 1 [3172], .cut 1 [3172], .cut 2 [1091], .cut 4 [1061], .cut 5 [], .cut 1 [2146], .cut 5 [], .cut 0 [1060], .cut 7 [1089], .cut 2 [1091], .cut 2 [1091], .cut 30 [1059], .cut 0 [1060], .cut 1 [3170], .cut 4 [1061], .cut 28 [], .cut 5 [], .cut 1 [1122], .cut 1 [1122], .cut 5 []] (by decide +kernel)

def group57_1States : List Position := (readCodes 9 0xb53a53953853b43a43943843b62).map (stepNumber 0xfffff0f0ccccc0c0 nodeState57)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group57_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group57_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 23 [1059], .cut 1 [34], .cut 7 [], .cut 5 [], .cut 1 [3106], .cut 2 [1091], .cut 1 [1124], .cut 1 [3172], .cut 2 [1091]] (by decide +kernel)

def nodeState58 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0x55505000444040, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5555505044444040], 24013677552484416, 72041032657453248, 6148909171917209664, 0)

def group58_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xfffff0f0ccccc0c0 nodeState58)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group58_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group58_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1124, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound58 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState58 :=
  joinSelected (ps := (group58_0States ++ [])) (codes := (readCodes 33 0x69c92769cc744d84974974d8c334974979271c7927c74927c744974d84974d8797797ba74dc78f78f0001d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group58_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group57_2States : List Position := (readCodes 3 0xb63a63963).map (stepNumber 0xfffff0f0ccccc0c0 nodeState57)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group57_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group57_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 12 [1061], .cut 28 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound57 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState57 :=
  joinSelected (ps := (group57_0States ++ (group57_1States ++ ([nodeState58] ++ (group57_2States ++ []))))) (codes := (readCodes 159 0xc741c71c7927bb09279271c71c7c74bb0bae4d869c4984971c71c749769c4974d81c71c7fbbc33c33497927497497c33497fbb9279270001c71c700069c69c0001c71c700069c69c000927927000e3be3b000927927000e3be3b000497497000fbbfbb000497497000fbbfbb0001c71c7ba73cf3c7ba71c71c70003cf1cfba7927927000e3be3b000927927ba7e3bb27ba7497497000fbbfbb000497497ba7fbbba70000007971d81c71c700069c69c0001c71c71d869c1d70009279271d8c331d81d89271d8000c33d2700000048700000078f000ba7ba71d80001d8000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group57_0 (verified_append group57_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState58] from ⟨nodeBound58, True.intro⟩) (verified_append group57_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))

def group56_1States : List Position := (readCodes 12 0xc51f41b41e41d41c41841d31931531f21e21).map (stepNumber 0xfffff0f0ccccc0c0 nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group56_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1061], .cut 5 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 0 [1060]] (by decide +kernel)

def nodeState59 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5555505044444040, 0x5555f0f04444c0c0], 6149085780972454080, 264913582866624, 6148909171917209664, 1)

def group59_0States : List Position := (readCodes 25 0x664564464763663563463753553762662562462b61761b51651b60760360660560860460060).map (stepNumber 0xfffff0f0ccccc0c0 nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group59_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061], .cut 8 [1061], .cut 30 [1059], .cut 2 [], .cut 8 [1061], .cut 2 [], .cut 2 [], .cut 2 [1027], .cut 0 [1060], .cut 30 [1059], .cut 1 [3075], .cut 30 [1059], .cut 13 [1061], .cut 12 [1061], .cut 13 [1061], .cut 12 [1061], .cut 30 [1059], .cut 30 [1059], .cut 1 [1], .cut 7 [], .cut 1 [2049], .cut 7 [], .cut 2 [1027], .cut 2 [], .cut 2 [1027]] (by decide +kernel)

def group59_1States : List Position := (readCodes 3 0xb65765764).map (stepNumber 0xfffff0f0ccccc0c0 nodeState59)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group59_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group59_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 1 [2051], .cut 0 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound59 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState59 :=
  joinSelected (ps := (group59_0States ++ (group59_1States ++ []))) (codes := (readCodes 132 0x69cc74000c74927000927927000927c74000c74c741c71c7927bb09279271c71c7c74bb0bae4d80004d84970004974970004974d80004d84d80004d84971c71c74970004974d81c71c7fbbc33c33497927497497c33497fbb9279274dc0004dc7970007977970007974dc0004dc4dc1c71c77973cf3c77971c71c74dc3cf1cfba7927927797e3b797797927797ba7e3bb277974974974dcfbb4dc4dc497497797fbb6970000001d80001c71c778f00078f000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group59_0 (verified_append group59_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

def group56_2States : List Position := (readCodes 1 0xe51).map (stepNumber 0xfffff0f0ccccc0c0 nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group56_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1060]] (by decide +kernel)

def nodeState60 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5555000044440000, 0x5555505044444040], 6148820867389587456, 264913582866624, 6148909171917209664, 3)

def group60_0States : List Position := (readCodes 22 0xb65765754654554454763563753653553453752652552452951551750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState60)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group60_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group60_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3075], .cut 2 [], .cut 2 [3075], .cut 2 [], .cut 1 [1027], .cut 30 [1059], .cut 5 [], .cut 18 [1060], .cut 5 [], .cut 28 [], .cut 1 [1], .cut 7 [], .cut 1 [2049], .cut 7 [], .cut 30 [1059], .cut 30 [1059], .cut 2 [3075], .cut 2 [], .cut 2 [3075], .cut 2 [], .cut 0 [1060], .cut 1 [3]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
