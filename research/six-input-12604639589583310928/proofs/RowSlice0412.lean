import RowSlice0411

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group1029_0States : List Position := (readCodes 2 0x320120).map (stepNumber 0xffffffffcccccccc nodeState1029)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1029_0 : verifiedNodes 0xffffffffcccccccc target 6 group1029_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1157, 2145], .cut 63 [3074, 1061]] (by decide +kernel)

def nodeState1030 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def nodeState1031 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333338c8c8c8c, 0x5050505040404040, 0x5555ffff4444cccc], 52428, 3435973836, 281470681795788, 0)

def group1031_0States : List Position := (readCodes 1 0x120).map (stepNumber 0xffffffffcccccccc nodeState1031)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1031_0 : verifiedNodes 0xffffffffcccccccc target 4 group1031_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [3141, 2086, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1031 : excluded 0xffffffffcccccccc target 5 nodeState1031 :=
  joinSelected (ps := (group1031_0States ++ [])) (codes := (readCodes 51 0x91869c9179174e34a39171c71c749849869c4d87ab4a39174d891749c7977974dc4dc7977974dc7974dc9177977974dc4d87971d81e678f78f1e678f91790790778f4d800078f7877871e678f)) (by decide) (by decide) (by decide +kernel) (verified_append group1031_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1030 : excluded 0xffffffffcccccccc target 6 nodeState1030 :=
  joinSelected (ps := ([nodeState1031] ++ [])) (codes := (readCodes 75 0xd3669c82369cc738239271c71c749849869c4d8bab8234d84d892749c7977974dc4dc7977974dc7974dc4dc7977974dc4d87971d892678f78fd2678f83382378f78f4d882678f787787ba778f69cb8fb8fe1c1e6b8fb8f1e6b8f0a3907907b8f0a64d8b8fb87b87797b8f78fb8f78f000)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState1031] from ⟨nodeBound1031, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group1029_1States : List Position := (readCodes 1 0x361).map (stepNumber 0xffffffffcccccccc nodeState1029)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1029_1 : verifiedNodes 0xffffffffcccccccc target 6 group1029_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3232, 1185]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1029 : excluded 0xffffffffcccccccc target 7 nodeState1029 :=
  joinSelected (ps := (group1029_0States ++ ([nodeState1030] ++ (group1029_1States ++ [])))) (codes := (readCodes 75 0xd36c3469c82369c82392792682349849869c4d8bab4d88268234d849c7977974dc4dc7977974dc79782b8237977974dc4d87971d892678f78fd2678f83382378f78f4d882678f787787ba778f69cb8fb8fe3a00069ce3a69ce3a1c70004d88264d88264dc7974dc79700078f00078f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1029_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1030] from ⟨nodeBound1030, True.intro⟩) (verified_append group1029_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1028_1States : List Position := (readCodes 10 0xc52f51b51e51651d51c51851451f50).map (stepNumber 0xffffffffcccccccc nodeState1028)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1028_1 : verifiedNodes 0xffffffffcccccccc target 7 group1028_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1152], .cut 6 [4, 1061], .cut 34 [2112], .cut 34 [2112], .cut 26 [1028], .cut 6 [2052, 1061], .cut 226 [1026], .cut 34 [2112], .cut 34 [2112], .cut 8 [3074, 1061]] (by decide +kernel)

def nodeState1032 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x50ff50ff40cc40cc, 0x5555ffff4444cccc], 5836472699329462476, 71777214291247308, 5787213826776645696, 1)

def group1032_0States : List Position := (readCodes 5 0x376176372361061).map (stepNumber 0xffffffffcccccccc nodeState1032)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1032_0 : verifiedNodes 0xffffffffcccccccc target 6 group1032_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [3074, 1061], .cut 34 [2112, 3205], .cut 77 [1026], .cut 56 [3074, 1061], .cut 225 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1032 : excluded 0xffffffffcccccccc target 7 nodeState1032 :=
  joinSelected (ps := (group1032_0States ++ [])) (codes := (readCodes 46 0x69c00069cd363cfc3469c82369ca2b823823a2b8231c79261c749849869c4d8a2e4d84d8a2e0874d88268234d800079779769c4dc1c779700078f78f0002abb8fb8f2ab)) (by decide) (by decide) (by decide +kernel) (verified_append group1032_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group1028_2States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState1028)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1028_2 : verifiedNodes 0xffffffffcccccccc target 7 group1028_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 184 [3074, 1061]] (by decide +kernel)

def nodeState1033 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5000500040004000, 0x5050505040404040, 0x5555ffff4444cccc], 5764695485038215168, 71777214291247308, 5787213826776645696, 3)

def group1033_0States : List Position := (readCodes 4 0x153172351051).map (stepNumber 0xffffffffcccccccc nodeState1033)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1033_0 : verifiedNodes 0xffffffffcccccccc target 6 group1033_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2112, 3076], .cut 34 [2112], .cut 45 [1088, 1028], .cut 27 [3076, 2148]] (by decide +kernel)

def nodeState1034 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555ffff4444cccc, 0x7333733340004000], 8301105202128240640, 3689348813882916864, 5764695485038215168, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1034 : excluded 0xffffffffcccccccc target 6 nodeState1034 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x69cc3482369c1c73cf9261c7d364d88268234d84dc82b79779782378f78fc230a3b0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group1033_1States : List Position := (readCodes 2 0x375254).map (stepNumber 0xffffffffcccccccc nodeState1033)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1033_1 : verifiedNodes 0xffffffffcccccccc target 6 group1033_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3074, 1061], .cut 79 [2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1033 : excluded 0xffffffffcccccccc target 7 nodeState1033 :=
  joinSelected (ps := (group1033_0States ++ ([nodeState1034] ++ (group1033_1States ++ [])))) (codes := (readCodes 38 0xd360003cfc3469c82369c8231c79261c782300000082349849869c4d80870004d88268234d849c49c0004dc79700078f78f0000a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1033_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState1034] from ⟨nodeBound1034, True.intro⟩) (verified_append group1033_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group1028_3States : List Position := (readCodes 20 0xf65b65765f64e64d64c64f54e54d54c54f63e63663d63c63463d53953553).map (stepNumber 0xffffffffcccccccc nodeState1028)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1028_3 : verifiedNodes 0xffffffffcccccccc target 7 group1028_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1028, 1059], .cut 27 [3076], .cut 27 [3076], .cut 6 [2, 3107], .cut 45 [1088], .cut 27 [3076], .cut 6 [2050, 3107], .cut 27 [3076], .cut 27 [3076], .cut 64 [3074, 1061], .cut 16 [3073, 1060], .cut 64 [3074, 1061], .cut 64 [3074, 1061], .cut 48 [3074, 1061], .cut 48 [3074, 1061], .cut 48 [3074, 1061], .cut 16 [1027, 3106], .cut 26 [2052], .cut 15 [2], .cut 45 [1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound1028 : excluded 0xffffffffcccccccc target 8 nodeState1028 :=
  joinSelected (ps := (group1028_0States ++ ([nodeState1029] ++ (group1028_1States ++ ([nodeState1032] ++ (group1028_2States ++ ([nodeState1033] ++ (group1028_3States ++ [])))))))) (codes := (readCodes 104 0x7a0000c74e3ac3400082369c69c000823e3a823000c7469c69c0008239268230009271c71c70009279269260008231c71c70004d869c49800082600049800082669c69c0004d80004d80000000000870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0000001c71c700078f00078f00078f1c71c70000000001d70000a31c71c7000b8f926b8f000b8f1c71c70000a39260a3)) (by decide) (by decide) (by decide +kernel) (verified_append group1028_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1029] from ⟨nodeBound1029, True.intro⟩) (verified_append group1028_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1032] from ⟨nodeBound1032, True.intro⟩) (verified_append group1028_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState1033] from ⟨nodeBound1033, True.intro⟩) (verified_append group1028_3 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def nodeState1035 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

end Rowsffffffffcccccccch11

end SixInput128114
