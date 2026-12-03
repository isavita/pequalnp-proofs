import RowSlice0044

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def nodeState34 : Position := ([0xc0c0, 0x8c8c8080, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 2358018176, 3435970752, 5787213826776645696, 2)

def nodeState35 : Position := ([0xc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330308c8c8080, 0x5050505040404040, 0x5555505044444040], 3689345504821149824, 2358018176, 3689345502463131648, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound35 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState35 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x91869c9179174f34b39179174b349869c4d87bb4e89174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d879778f917907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro)

def group34_0States : List Position := (readCodes 1 0x151).map (stepNumber 0xfffff0f0ccccc0c0 nodeState34)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group34_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group34_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [100, 1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound34 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState34 :=
  joinSelected (ps := ([nodeState35] ++ (group34_0States ++ []))) (codes := (readCodes 51 0x926c3491791769cc33917917c3349869c4d87bb4d8917c6691749c7977974dc4dc7977974dc797c7a9177977974dc4d879769c4b369c4f30000004d8c664d8c664dc7974dc79778f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState35] from ⟨nodeBound35, True.intro⟩) (verified_append group34_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)))

def group33_1States : List Position := (readCodes 13 0xb65765754654554454953553752652552452751).map (stepNumber 0xfffff0f0ccccc0c0 nodeState33)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group33_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group33_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 5 [67], .cut 23 [], .cut 5 [67], .cut 18 [100], .cut 1 [100, 1058], .cut 22 [67], .cut 1 [100], .cut 1 [100, 3106], .cut 1 [100], .cut 1 [100, 3106], .cut 14 [100], .cut 1 [100, 34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound33 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState33 :=
  joinSelected (ps := (group33_0States ++ ([nodeState34] ++ (group33_1States ++ [])))) (codes := (readCodes 66 0x1c7c74e3ac3492769c69c927e3a927c7469c69cc33000c33927000927927000927c33000c330000004974dc0004dc7970007977970007974dc0004dc4b30004b30000000000000000004b30004b31d80001d878f00078f78f00078f1d80001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group33_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState34] from ⟨nodeBound34, True.intro⟩) (verified_append group33_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))

def group1_5States : List Position := (readCodes 4 0xf54e54d54c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group1_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [100], .cut 1 [100], .cut 1 [100], .cut 1 [100]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState1 :=
  joinSelected (ps := (group1_0States ++ ([nodeState2] ++ (group1_1States ++ ([nodeState9] ++ (group1_2States ++ ([nodeState27] ++ (group1_3States ++ ([nodeState31] ++ (group1_4States ++ ([nodeState33] ++ (group1_5States ++ [])))))))))))) (codes := (readCodes 192 0xc749269260009271c71c7000927926926000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c66927c66000c66c33c660004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcbbb4dc0004dc497497000797bbb6970004f41c71c70004b39269260004b31c71c70004f4926ba00000000009170000004974970004b3c66c660004b3497497000000c66c660006bb7977970004b3ba7b970004b37977970006bbba77a70001d81c71c700078f69c78f00078f1c71c70001d869c1d700000000000000000000048700078f0007870001d87977870001d80001d800078f79778f000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group1_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState2] from ⟨nodeBound2, True.intro⟩) (verified_append group1_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState9] from ⟨nodeBound9, True.intro⟩) (verified_append group1_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState27] from ⟨nodeBound27, True.intro⟩) (verified_append group1_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState31] from ⟨nodeBound31, True.intro⟩) (verified_append group1_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState33] from ⟨nodeBound33, True.intro⟩) (verified_append group1_5 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))))))))

def group0_0States : List Position := (readCodes 2 0xd10c10).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 2 []] (by decide +kernel)

def nodeState36 : Position := ([0xcccc0000, 0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 3435921408, 3435970752, 264913582866624, 2)

def group36_0States : List Position := (readCodes 13 0xf30e30a30d30930c30f20e20d20c20f10b10710).map (stepNumber 0xfffff0f0ccccc0c0 nodeState36)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group36_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group36_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [], .cut 1 [100], .cut 2 [], .cut 3 [2181], .cut 19 [], .cut 11 [2181], .cut 5 [2115], .cut 6 [2181], .cut 2 [], .cut 2 [], .cut 7 [], .cut 7 [2084], .cut 2 []] (by decide +kernel)

def nodeState37 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5555505044444040], 3689345505899053056, 3435921408, 3689345502463131648, 1)

def group37_0States : List Position := (readCodes 19 0xc21f40e40d40c40f30e30d30c30f20e20a20d20920c20f10e10d10c10).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 1 [2148], .cut 6 [2181, 1088], .cut 2 [], .cut 2 [], .cut 27 [], .cut 2 [], .cut 2 [], .cut 1 [2148], .cut 1 [2148], .cut 2 [], .cut 1 [2148], .cut 2 [], .cut 2 [], .cut 8 [2181, 1088], .cut 2 [], .cut 5 [2115]] (by decide +kernel)

def nodeState38 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x33333030cccc0000, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group38_0States : List Position := (readCodes 24 0xb53a53953853b43a43943843b42842b32732a51951b41841b31731b21621730630530430).map (stepNumber 0xfffff0f0ccccc0c0 nodeState38)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group38_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group38_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [1058], .cut 1 [1060, 2181], .cut 2 [1058], .cut 1 [3108, 2181], .cut 5 [2115], .cut 10 [2148], .cut 1 [3106, 2181], .cut 10 [2148], .cut 5 [2115], .cut 28 [2148], .cut 12 [1091, 2214, 1120], .cut 13 [1091, 2214, 1120], .cut 1 [2082, 2181], .cut 5 [2115], .cut 2 [1058], .cut 7 [2113, 2117], .cut 7 [2084], .cut 2 [2115], .cut 2 [67], .cut 7 [2084], .cut 29 [], .cut 12 [2181, 1088], .cut 12 [2181, 1088], .cut 23 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound38 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState38 :=
  joinSelected (ps := (group38_0States ++ [])) (codes := (readCodes 108 0x1d869c1d778f1c71c778f69c78f1d81c71c70001c71c70003cf3cf0001c71c70003cf3cf0001d81d800078f78f0001d81d800078f78f4d869c4984971c71c749769c4974d81c71c7000c3348749778f487497c3349700078f78f000000bbb4dc1c71c70003cf3cf0001c71c74dc3cf3cf0001d81d84dc78f78f4dc1d81d800078f78f0000007970004974974dc0004dcb8f000b8f917000917917000917b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group38_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group37_1States : List Position := (readCodes 9 0xe41d41c41f31e31d31c31f21e21).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [2115], .cut 10 [2148], .cut 5 [2115], .cut 19 [], .cut 5 [2115], .cut 30 [], .cut 5 [2115], .cut 12 [2181, 1088], .cut 13 [2181, 1088]] (by decide +kernel)

def nodeState39 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group39_0States : List Position := (readCodes 18 0xb54754743643543443752552742642542442941541740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState39)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group39_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group39_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3074], .cut 1 [2148, 1061], .cut 2 [3074], .cut 1 [2148, 3109], .cut 1 [2148, 1059], .cut 12 [2181, 1088], .cut 10 [2148], .cut 23 [], .cut 10 [2148], .cut 23 [], .cut 23 [], .cut 23 [], .cut 28 [2148], .cut 19 [], .cut 30 [], .cut 19 [], .cut 5 [2115], .cut 1 [2, 2181]] (by decide +kernel)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
