import RowSlice0254

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group74_4States : List Position := (readCodes 5 0xc32f51e51a51d51).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_4 : verifiedNodes 0xffffffffcccccccc target 7 group74_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1060], .cut 15 [133, 1088], .cut 15 [133, 1088], .cut 34 [133, 1088], .cut 50 [133, 1088]] (by decide +kernel)

def nodeState122 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x333333330000cccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group122_0States : List Position := (readCodes 22 0x454054b43743a62962b42742b32632b41741341641541841441041740640540440).map (stepNumber 0xffffffffcccccccc nodeState122)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group122_0 : verifiedNodes 0xffffffffcccccccc target 6 group122_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [133, 1088], .cut 9 [133, 1088], .cut 69 [133, 1088], .cut 9 [133, 1088], .cut 3 [68, 166, 1120], .cut 3 [68, 166, 1120], .cut 102 [133, 1088], .cut 13 [133, 1088], .cut 3 [2116, 166, 1120], .cut 13 [133, 1088], .cut 13 [133, 1088], .cut 55 [133, 1088], .cut 8 [133, 1088], .cut 38 [133, 1088], .cut 1 [3139, 166, 1120], .cut 38 [133, 1088], .cut 77 [133, 1088], .cut 56 [1091, 166, 1120], .cut 1 [2115, 166, 1120], .cut 8 [133, 1088], .cut 78 [34], .cut 78 [34]] (by decide +kernel)

def nodeState123 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x333033300000ccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 230531523504245964, 1152657617735912652, 3689348813882969292, 0)

def group123_0States : List Position := (readCodes 2 0x331031).map (stepNumber 0xffffffffcccccccc nodeState123)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group123_0 : verifiedNodes 0xffffffffcccccccc target 5 group123_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [1091, 166, 1120, 2], .cut 1 [3108, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound123 : excluded 0xffffffffcccccccc target 6 nodeState123 :=
  joinSelected (ps := (group123_0States ++ [])) (codes := (readCodes 25 0x1c769c1c769c1c73cf1c73cf82308728f087497797c7ac7a797000a7aa7a000b0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group123_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group122_1States : List Position := (readCodes 3 0x654254954).map (stepNumber 0xffffffffcccccccc nodeState122)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group122_1 : verifiedNodes 0xffffffffcccccccc target 6 group122_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [133, 1088], .cut 51 [2082], .cut 78 [2082]] (by decide +kernel)

def nodeState124 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 922126094231666688, 1152657617735912652, 3689348813882969292, 2)

def group124_0States : List Position := (readCodes 2 0x231131).map (stepNumber 0xffffffffcccccccc nodeState124)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group124_0 : verifiedNodes 0xffffffffcccccccc target 5 group124_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 87 [1092, 166, 1120], .cut 53 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound124 : excluded 0xffffffffcccccccc target 6 nodeState124 :=
  joinSelected (ps := (group124_0States ++ [])) (codes := (readCodes 25 0x1c769c1c769c69c1c769c1c78234970874970877977974dcc7aa7a000000a7a9074b34b3907)) (by decide) (by decide) (by decide +kernel) (verified_append group124_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group122_2States : List Position := (readCodes 5 0xb64a64964864b54).map (stepNumber 0xffffffffcccccccc nodeState122)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group122_2 : verifiedNodes 0xffffffffcccccccc target 6 group122_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [133, 1088], .cut 79 [133, 1088], .cut 27 [133, 1088], .cut 27 [133, 1088], .cut 55 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound122 : excluded 0xffffffffcccccccc target 7 nodeState122 :=
  joinSelected (ps := (group122_0States ++ ([nodeState123] ++ (group122_1States ++ ([nodeState124] ++ (group122_2States ++ [])))))) (codes := (readCodes 120 0x8641c71c782369c69c8231c71c786469c69c0001c71c70003cf3cf0001c71c70003cf3cf0008238230000000000008238230000000004d869c4980871c708708769c0874d81c70c749782349708792708708782308749792749700000028f4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc000000000a7a000a7aa7a000a7a000000000b0f000b0f907000907907000907b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group122_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState123] from ⟨nodeBound123, True.intro⟩) (verified_append group122_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState124] from ⟨nodeBound124, True.intro⟩) (verified_append group122_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group74_5States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_5 : verifiedNodes 0xffffffffcccccccc target 7 group74_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

def nodeState125 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group125_0States : List Position := (readCodes 14 0x932532b31731331631531831431031730630530430).map (stepNumber 0xffffffffcccccccc nodeState125)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group125_0 : verifiedNodes 0xffffffffcccccccc target 6 group125_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088], .cut 9 [133, 1088], .cut 12 [133, 1088], .cut 9 [133, 1088], .cut 3 [68, 166, 1120], .cut 3 [68, 166, 1120], .cut 6 [3139, 166, 1120], .cut 103 [133, 1088], .cut 3 [2116, 166, 1120], .cut 6 [3139, 166, 1120], .cut 6 [3139, 166, 1120], .cut 6 [3139, 166, 1120], .cut 1 [1091, 166, 1120], .cut 38 [133, 1088]] (by decide +kernel)

def nodeState126 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444], 3746770585318640844, 71777214291247308, 3689348813882969292, 1)

def group126_0States : List Position := (readCodes 1 0x352).map (stepNumber 0xffffffffcccccccc nodeState126)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group126_0 : verifiedNodes 0xffffffffcccccccc target 5 group126_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088, 1029]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound126 : excluded 0xffffffffcccccccc target 6 nodeState126 :=
  joinSelected (ps := (group126_0States ++ [])) (codes := (readCodes 42 0x1c77971c77981c769c1c769ca2b4980870870c74e008708779749708708749769c1c769c1c70007974dc797a23823c7a823287ba7797ba7797797907907ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group126_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group125_1States : List Position := (readCodes 6 0x853b43743b62862a52).map (stepNumber 0xffffffffcccccccc nodeState125)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group125_1 : verifiedNodes 0xffffffffcccccccc target 6 group125_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3139, 166, 1120], .cut 41 [3139, 166, 1120], .cut 77 [133, 1088], .cut 50 [133, 1088], .cut 1 [67, 166, 1120], .cut 85 [133, 1088]] (by decide +kernel)

def nodeState127 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f333f330c00cccc, 0x5555555544444444], 4554053136678964428, 1080880403444665344, 3689348813882969292, 1)

def group127_0States : List Position := (readCodes 2 0x351051).map (stepNumber 0xffffffffcccccccc nodeState127)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group127_0 : verifiedNodes 0xffffffffcccccccc target 5 group127_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088], .cut 8 [133, 1088, 3206]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound127 : excluded 0xffffffffcccccccc target 6 nodeState127 :=
  joinSelected (ps := (group127_0States ++ [])) (codes := (readCodes 33 0x1c77a01c77a01c769c1c769c8234980870870c7497087087497497087087497797c7a4dc797000a7aa7a0004b39079074b3)) (by decide) (by decide) (by decide +kernel) (verified_append group127_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group125_2States : List Position := (readCodes 6 0xb63a63963863b53a53).map (stepNumber 0xffffffffcccccccc nodeState125)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group125_2 : verifiedNodes 0xffffffffcccccccc target 6 group125_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [133, 1088], .cut 85 [133, 1088], .cut 26 [133, 1088], .cut 104 [133, 1088], .cut 46 [133, 1088], .cut 26 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound125 : excluded 0xffffffffcccccccc target 7 nodeState125 :=
  joinSelected (ps := (group125_0States ++ ([nodeState126] ++ (group125_1States ++ ([nodeState127] ++ (group125_2States ++ [])))))) (codes := (readCodes 114 0x8641c71c782369c69c8231c71c786469c69c4d869c4980871c708708769c0874d81c70c749782349708792708708782308749792749700069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b00082382300000028f0001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b7970000004dc000000000a7a000a7aa7a000a7a0000000009070009076bb0006bb6bb0006bb907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group125_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState126] from ⟨nodeBound126, True.intro⟩) (verified_append group125_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState127] from ⟨nodeBound127, True.intro⟩) (verified_append group125_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
