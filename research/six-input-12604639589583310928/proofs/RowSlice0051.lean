import RowSlice0050

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound60 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState60 :=
  joinSelected (ps := (group60_0States ++ [])) (codes := (readCodes 126 0x69cc741c71c7927bb09279271c71c7c74bb0bae927000927c33000c33c33000c339270009274d80004d84971c71c74970004974d81c71c74d80004d84970004974970004974d80004d8fbbc33c33497927497497c33497fbb9279274dc1c71c77973cf3c77971c71c74dc3cf1cf4dc0004dc7970007977970007974dc0004dcba7927927797e3b797797927797ba7e3bb277974974974dcfbb4dc4dc497497797fbb69700000078f907000907d17000d17d17000d17907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group60_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group56_3States : List Position := (readCodes 11 0xe52d52c52f42e42d42c42f32e32d32c32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group56_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 35 [], .cut 5 [], .cut 10 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 2 [], .cut 5 [], .cut 12 [1061], .cut 13 [1061]] (by decide +kernel)

def nodeState61 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030ccccc0c0, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group61_0States : List Position := (readCodes 24 0xb65765664464754654554454763563753653553453952552751651551451750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState61)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group61_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group61_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 1 [1028], .cut 2 [3074], .cut 1 [3076], .cut 4 [1061], .cut 30 [1059], .cut 4 [1061], .cut 28 [], .cut 1 [1026], .cut 12 [1061], .cut 10 [], .cut 35 [3074], .cut 10 [], .cut 35 [3074], .cut 35 [3074], .cut 35 [3074], .cut 2 [3074], .cut 1 [1028], .cut 2 [3074], .cut 1 [3076], .cut 2 [3074], .cut 2 [3074], .cut 5 [], .cut 1 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound61 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState61 :=
  joinSelected (ps := (group61_0States ++ [])) (codes := (readCodes 90 0x3cfc741c71c79270009279271c71c7c74000c73927000927e3b000e3be3b000e3b9270009274d80004984971c71c74970004974d81c71c7497000497fbb000fbbfbb000fbb497000497fbbc33c33497927497497c33497fbb9279270000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group61_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group56_4States : List Position := (readCodes 12 0xf54e54d54c54f53e53d53c53f43e43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState56)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group56_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group56_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 14 [], .cut 35 [], .cut 15 [], .cut 35 [], .cut 2 [], .cut 2 [], .cut 2 [], .cut 2 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound56 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState56 :=
  joinSelected (ps := (group56_0States ++ ([nodeState57] ++ (group56_1States ++ ([nodeState59] ++ (group56_2States ++ ([nodeState60] ++ (group56_3States ++ ([nodeState61] ++ (group56_4States ++ [])))))))))) (codes := (readCodes 168 0xc741c71c7000927bb09270009271c71c7000c74bb0bae0004d869c4980004971c71c700049769c4970004d81c71c7000fbbc33c33000497927497000497c33497000fbb9279270004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba7927927000797e3b797000797927797000ba7e3bb270007974974970004dcfbb4dc0004dc497497000797fbb6970001d81c71c700078f69c78f00078f1c71c70001d869c1d700000092792700078fc3378f00078f92778f000000c33d2700000000048700078fba77870001d87977870001d8ba71d800078f79778f0001e61c71c70009079269070009071c71c70001e6926d18000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group56_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState57] from ⟨nodeBound57, True.intro⟩) (verified_append group56_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState59] from ⟨nodeBound59, True.intro⟩) (verified_append group56_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState60] from ⟨nodeBound60, True.intro⟩) (verified_append group56_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState61] from ⟨nodeBound61, True.intro⟩) (verified_append group56_4 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))))))

def group0_3States : List Position := (readCodes 2 0xd40940).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 []] (by decide +kernel)

def nodeState62 : Position := ([0x44444040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 1145323584, 3435970752, 6148909171917209664, 0)

def group62_0States : List Position := (readCodes 21 0xc40840f30b30e30a30d30930c30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xfffff0f0ccccc0c0 nodeState62)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group62_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group62_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 1 [2052], .cut 8 [], .cut 0 [], .cut 0 [4], .cut 30 [], .cut 26 [], .cut 30 [], .cut 26 [], .cut 0 [], .cut 0 [4], .cut 1 [2], .cut 3 [5], .cut 11 [], .cut 26 [], .cut 11 [], .cut 11 [5], .cut 1 [2050], .cut 5 [3], .cut 14 [], .cut 14 [4]] (by decide +kernel)

def nodeState63 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xf0f00004c4c4040, 0x3333303000000000, 0x5555505044444040], 1085086036499644480, 1145323584, 1085086035421691904, 1)

def group63_0States : List Position := (readCodes 25 0x743742642542442632432a51951741641541441931531950550740640540440630430610410).map (stepNumber 0xfffff0f0ccccc0c0 nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group63_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1025], .cut 2 [1025], .cut 6 [5, 1120], .cut 2 [1025], .cut 15 [4], .cut 1 [1060], .cut 15 [2052], .cut 1 [3108], .cut 2 [1025], .cut 1 [4, 1088], .cut 7 [4, 3136], .cut 7 [4, 3136], .cut 8 [133], .cut 7 [], .cut 8 [3205], .cut 7 [], .cut 1 [4, 1088], .cut 1 [4, 1088], .cut 5 [3, 1088], .cut 5 [3, 1088], .cut 3 [67], .cut 11 [1091], .cut 3 [2115], .cut 11 [3139], .cut 8 [2117]] (by decide +kernel)

def group63_1States : List Position := (readCodes 4 0x863a53953b43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group63_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 1 [4, 1088], .cut 1 [4, 1088], .cut 14 [4, 1088]] (by decide +kernel)

def nodeState64 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00004c4c4040, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group64_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xfffff0f0ccccc0c0 nodeState64)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group64_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group64_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound64 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState64 :=
  joinSelected (ps := (group64_0States ++ [])) (codes := (readCodes 33 0x4d7c3469c92769cc3349792749749849869c4d84970004974d84d8927c334d84976974974dc48748778f4974977bb4971e8)) (by decide) (by decide) (by decide +kernel) (verified_append group64_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group63_2States : List Position := (readCodes 8 0xb64a64964864b54a54954854).map (stepNumber 0xfffff0f0ccccc0c0 nodeState63)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group63_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group63_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [4, 1088], .cut 1 [4, 1088], .cut 1 [], .cut 14 [4], .cut 1 [1025], .cut 1 [2049], .cut 14 [3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound63 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState63 :=
  joinSelected (ps := (group63_0States ++ (group63_1States ++ ([nodeState64] ++ (group63_2States ++ []))))) (codes := (readCodes 225 0xc7492692692769c69c927926926c7469c69c00069c1c70009261c700069c69c000926926000c33c33000927927000c33c3300092792700069c69c49792649749769c4970009264d7497c33497000927927000c33c334979274970000004d84dc92649c79769c7977979267974dc69c4dc797927797c7ae3bc7ac7a927927797e3b797ba7000ba7797000797797000797ba7000ba77974974974dc0004dc4dc4974977970006971d89261d878f69c78f78f92678f1d869c1d878f92778f000c33c3300092792778fc3378f1d80001d878f00078f78f00078f1d80001d800000048778fba77871d87977871d8ba71d878f79778f1e869c69c4b39269264b369c69c1e8926fa00000001e61e8000b8f4b3000b8f4b30004b31e80001e81e84974974b30004b34b34974971e80001e83f07977971e8ba7ba71e87977973f0ba7ba74b378f78f1e80001e81e878f78f4b30004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group63_0 (verified_append group63_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState64] from ⟨nodeBound64, True.intro⟩) (verified_append group63_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
