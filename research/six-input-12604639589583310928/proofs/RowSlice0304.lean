import RowSlice0303

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState414 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592520670412, 49344, 1085102592520621068, 1)

def group414_0States : List Position := (readCodes 6 0x250150050320120310).map (stepNumber 0xffffffffcccccccc nodeState414)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group414_0 : verifiedNodes 0xffffffffcccccccc target 6 group414_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [69, 166, 1152], .cut 13 [3141], .cut 6 [3205, 166, 1152], .cut 1 [2117, 160], .cut 1 [1093], .cut 12 [2181]] (by decide +kernel)

def nodeState415 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group415_0States : List Position := (readCodes 3 0x41331031).map (stepNumber 0xffffffffcccccccc nodeState415)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group415_0 : verifiedNodes 0xffffffffcccccccc target 5 group415_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 1120, 2183, 1152], .cut 6 [133, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound415 : excluded 0xffffffffcccccccc target 6 nodeState415 :=
  joinSelected (ps := (group415_0States ++ [])) (codes := (readCodes 81 0x1c769c1c769c1c77a01c77a082392782392769c1c769c1c78239270870878661c73c71c71cf4dc7977974dc7974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0000002dc2dc0000dc797ba77971c7d171c7d180a3d17d170a39079070a3d17d170a3807807797d177972a3d170a3917917)) (by decide) (by decide) (by decide +kernel) (verified_append group415_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group414_1States : List Position := (readCodes 4 0x351051341041).map (stepNumber 0xffffffffcccccccc nodeState414)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group414_1 : verifiedNodes 0xffffffffcccccccc target 6 group414_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 12 [133, 1120], .cut 12 [133], .cut 1 [2117, 3174]] (by decide +kernel)

def nodeState416 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group416_0States : List Position := (readCodes 4 0x41331031350).map (stepNumber 0xffffffffcccccccc nodeState416)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group416_0 : verifiedNodes 0xffffffffcccccccc target 5 group416_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1120], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1152, 1160], .cut 6 [2117, 166, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound416 : excluded 0xffffffffcccccccc target 6 nodeState416 :=
  joinSelected (ps := (group416_0States ++ [])) (codes := (readCodes 58 0x1c70a31c70e31c77a01c77a00a39270a392769c1c769c1c70a39270a39270e61c73c71c71cf0a37977972a37974dc4dc7977974dc4dc7971c729c1c72dc0a32dc2dc4a378f78f2dc0000002dc2dc0000dc797ba7797000)) (by decide) (by decide) (by decide +kernel) (verified_append group416_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group414_2States : List Position := (readCodes 3 0x52342042).map (stepNumber 0xffffffffcccccccc nodeState414)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group414_2 : verifiedNodes 0xffffffffcccccccc target 6 group414_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 166, 1152], .cut 6 [2117, 166, 1152], .cut 6 [2117, 166]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound414 : excluded 0xffffffffcccccccc target 7 nodeState414 :=
  joinSelected (ps := (group414_0States ++ ([nodeState415] ++ (group414_1States ++ ([nodeState416] ++ (group414_2States ++ [])))))) (codes := (readCodes 95 0x8241c78231c71c77a01c77a082392782392769c1c769c1c78239278239278661c73c71c71cf79782b8237977974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0000002dc2dc0000dc797ba77971c70a31c70e30000000a30a30000000a30007970a37972a32dc0a32dc4a31c769c1c769c0000000000000877974dc7974dc0002dc0002dc000)) (by decide) (by decide) (by decide +kernel) (verified_append group414_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState415] from ⟨nodeBound415, True.intro⟩) (verified_append group414_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState416] from ⟨nodeBound416, True.intro⟩) (verified_append group414_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState417 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000c0c0, 0x5555555544444444], 3689348813882966208, 49344, 3689348813882916864, 1)

def group417_0States : List Position := (readCodes 24 0xb50750350a50950550150850940540b30a30930830b20720320a20920520120820b10710).map (stepNumber 0xffffffffcccccccc nodeState417)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group417_0 : verifiedNodes 0xffffffffcccccccc target 6 group417_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 6 [69, 166, 1120], .cut 1 [2117, 160, 1120], .cut 13 [69, 1088], .cut 13 [69, 1088], .cut 13 [69, 1088], .cut 13 [69, 1088], .cut 6 [3205, 166, 1120], .cut 14 [2117, 1093], .cut 6 [3205, 166, 1120], .cut 8 [2117, 160, 1120], .cut 165 [], .cut 139 [133, 1088], .cut 162 [2117, 160, 1120], .cut 65 [130, 1088], .cut 6 [1093, 166, 1120], .cut 1 [2117, 160, 1120], .cut 16 [2084], .cut 16 [2084], .cut 16 [2084, 128], .cut 13 [69, 1088], .cut 1 [], .cut 1 [2117], .cut 1 [2117, 160, 1120]] (by decide +kernel)

def nodeState418 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000c0c0, 0x5555555544444444], 1077952576, 3233857728, 6148914690950186052, 0)

def group418_0States : List Position := (readCodes 4 0x350150320120).map (stepNumber 0xffffffffcccccccc nodeState418)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group418_0 : verifiedNodes 0xffffffffcccccccc target 5 group418_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2117, 160, 1120], .cut 33 [2117, 160, 1120], .cut 34 [2117, 160, 1120], .cut 27 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound418 : excluded 0xffffffffcccccccc target 6 nodeState418 :=
  joinSelected (ps := (group418_0States ++ [])) (codes := (readCodes 75 0x82469c82369c49849869c4d84d88668234d849c7977974dc79782b8237977974dc4d879729c29c9262dc78f78f8232dc0d80d82dc4d80dc797ba779769c0a369cfa00a38231e60a34d80a34d81e67970a37972a32dc0a32dc4a31c70008230008234977974dc7974dc0002dc0002dc907)) (by decide) (by decide) (by decide +kernel) (verified_append group418_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState419 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000c0c0, 0x5555555544444444, 0x55555555c4c4c4c4], 6148914693106091204, 3233857728, 6148914690950186052, 1)

def group419_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState419)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group419_0 : verifiedNodes 0xffffffffcccccccc target 5 group419_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1088, 1094], .cut 15 [2117, 160, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound419 : excluded 0xffffffffcccccccc target 6 nodeState419 :=
  joinSelected (ps := (group419_0States ++ [])) (codes := (readCodes 81 0x69c8648238238641c77a01c77a08664974974d84981c74971c74978660870874dc7977974dc1c73c71c71cf79782b8237974974dc4976972dc0000002dc1c77a01c72dc78f78f8232dc0970972dc4970dc797ba77970e49079070e41c79071c7fa0b8f907907d179070a3807807b0790790790fd079079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group419_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group417_1States : List Position := (readCodes 11 0x751a51951551151b41741541841b60a60).map (stepNumber 0xffffffffcccccccc nodeState417)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group417_1 : verifiedNodes 0xffffffffcccccccc target 6 group417_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 160, 1120], .cut 17 [130, 1088], .cut 12 [133, 1088], .cut 65 [130, 1088], .cut 12 [133, 1088], .cut 12 [133, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 128], .cut 164 [1061], .cut 1 [2117]] (by decide +kernel)

def nodeState420 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000c0c0, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group420_0States : List Position := (readCodes 2 0x330130).map (stepNumber 0xffffffffcccccccc nodeState420)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group420_0 : verifiedNodes 0xffffffffcccccccc target 5 group420_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1124, 102, 1120], .cut 70 [3170, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound420 : excluded 0xffffffffcccccccc target 6 nodeState420 :=
  joinSelected (ps := (group420_0States ++ [])) (codes := (readCodes 45 0x1c769c1c71d769c1c769c1c78231d88231d81c729c1c72dc78f78f1d82dc8662dc2dcbbb1c73c71c71cf1d882b1d83d8ba3ba3866a667972dc0a32dc6ab0002dc0002dc)) (by decide) (by decide) (by decide +kernel) (verified_append group420_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
