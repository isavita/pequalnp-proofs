import RowSlice0170

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffff0000cccch9
def nodeState5 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x5555555500004444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group5_0States : List Position := (readCodes 25 0xd40c40840440040f30b30e30630d30c30830430f20b20e20d20c20820f10e10a10d10910c10).map (stepNumber 0xffffffff0000cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_0 : verifiedNodes 0xffffffff0000cccc target 6 group5_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 2 [1061], .cut 1 [1060], .cut 1 [1060], .cut 18 [1061], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 8 [1061], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 8 [], .cut 1 [1060], .cut 8 [1061], .cut 1 [1060], .cut 1 [1060]] (by decide +kernel)

def group5_1States : List Position := (readCodes 25 0xe51d51c51f41e41d41c41f31e31d31c31f21e21d21c21f50e50a50d50950c50f40b40e40640).map (stepNumber 0xffffffff0000cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_1 : verifiedNodes 0xffffffff0000cccc target 6 group5_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 19 [3109], .cut 1 [1060], .cut 1 [1060], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059]] (by decide +kernel)

def group5_2States : List Position := (readCodes 8 0xc42f32732e32d32532c32f51).map (stepNumber 0xffffffff0000cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_2 : verifiedNodes 0xffffffff0000cccc target 6 group5_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [1059], .cut 11 [1061], .cut 11 [1061], .cut 11 [1061], .cut 20 [], .cut 11 [1061], .cut 11 [1061], .cut 6 [1059]] (by decide +kernel)

def nodeState6 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x3f3f3f3f0000cccc, 0x5555555500004444], 4557430887737773260, 1085102592318508044, 3689348813882969292, 1)

def group6_0States : List Position := (readCodes 3 0x353350050).map (stepNumber 0xffffffff0000cccc nodeState6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group6_0 : verifiedNodes 0xffffffff0000cccc target 5 group6_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [], .cut 1 [1060], .cut 12 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound6 : excluded 0xffffffff0000cccc target 6 nodeState6 :=
  joinSelected (ps := (group6_0States ++ [])) (codes := (readCodes 30 0x1c7bb01c7bb01c70a31c70e3b8f1e61c79071c70008238260870870c7bab0a3087ba7c7ac7aba7000a7aa7a000)) (by decide) (by decide) (by decide +kernel) (verified_append group6_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group5_3States : List Position := (readCodes 5 0xe52d52c52f42e42).map (stepNumber 0xffffffff0000cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_3 : verifiedNodes 0xffffffff0000cccc target 6 group5_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1060], .cut 9 [], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060]] (by decide +kernel)

def nodeState7 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x5050505000004040, 0x5555555500004444], 5787213825698709568, 1085102592318508044, 6148914689804878916, 3)

def group7_0States : List Position := (readCodes 2 0x250150).map (stepNumber 0xffffffff0000cccc nodeState7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group7_0 : verifiedNodes 0xffffffff0000cccc target 5 group7_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 7 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound7 : excluded 0xffffffff0000cccc target 6 nodeState7 :=
  joinSelected (ps := (group7_0States ++ [])) (codes := (readCodes 27 0x1c70a4b8fb8f0e30a3b8fb8f0a31e69079071e61e69079071e6823087c7aba7ba7c7aa7a000000a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group7_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group5_4States : List Position := (readCodes 10 0xe54d54c54f53e53d53c53f43b43743).map (stepNumber 0xffffffff0000cccc nodeState5)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group5_4 : verifiedNodes 0xffffffff0000cccc target 6 group5_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 5 [1061], .cut 5 [1061], .cut 21 [3109], .cut 20 [], .cut 21 [3109], .cut 21 [3109], .cut 14 [], .cut 15 [3109], .cut 16 [1027]] (by decide +kernel)

def nodeState8 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x4444444400000000, 0x5555555500004444], 4919131751843889152, 3689348813882969292, 6148914689804878916, 3)

def group8_0States : List Position := (readCodes 3 0x153250150).map (stepNumber 0xffffffff0000cccc nodeState8)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group8_0 : verifiedNodes 0xffffffff0000cccc target 5 group8_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 7 [], .cut 15 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound8 : excluded 0xffffffff0000cccc target 6 nodeState8 :=
  joinSelected (ps := (group8_0States ++ [])) (codes := (readCodes 15 0xbb0b8f000087babbab087c7aba7ba7c7aa7a000000a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group8_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound5 : excluded 0xffffffff0000cccc target 7 nodeState5 :=
  joinSelected (ps := (group5_0States ++ (group5_1States ++ (group5_2States ++ ([nodeState6] ++ (group5_3States ++ ([nodeState7] ++ (group5_4States ++ ([nodeState8] ++ []))))))))) (codes := (readCodes 228 0xe41c71c7000b8fbb0b8f000b8f1c71c70000e4bb00e30001e69261e60009071c71c70009079269070001e61c71c7000000000823000866e3a8260000871c7087000087e3a0870008661c70c7000bab0a30a3000087b8f0870000870a3087000babb8fb8f0000870000870008669078070008660000e6000087907087000c7a1c71c7000ba73cf3c7000ba71c71c7000c7a3cf1cf000ba70a3b87000c7ab8fb87000c7a0a30a3000ba7b8fb8f000ba7907907000c7ab0f90f000c7a907907000ba7b0fb07000ba7087087000c7a28f08f000c7a087087000ba728f287000a7a1c71c7000000d369360000001c71c7000a7ad36d26000000b8fb8f000a7a000f8f000a7ab8fb8f000000000000000000907907000a7a000a7a000a7a907907000000000d07000000087087000a7ac76fab000a7a087087000000c76c66000a7aba7ba7000000fb7fa7000000ba7ba7000a7afb7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group5_0 (verified_append group5_1 (verified_append group5_2 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState6] from ⟨nodeBound6, True.intro⟩) (verified_append group5_3 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group5_4 (verified_append (show verifiedNodes 0xffffffff0000cccc target 6 [nodeState8] from ⟨nodeBound8, True.intro⟩) (show verifiedNodes 0xffffffff0000cccc target 6 [] from True.intro)))))))))

def nodeState9 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x5555555500004444], 3689348813882969292, 52428, 3689348813882916864, 1)

def group9_0States : List Position := (readCodes 3 0xa60960860).map (stepNumber 0xffffffff0000cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_0 : verifiedNodes 0xffffffff0000cccc target 6 group9_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1061], .cut 13 [1061], .cut 13 [1061]] (by decide +kernel)

def nodeState10 : Position := ([0xffff0000cccc, 0xff00ff000000cc, 0xf0f0f0f00000c0c, 0x3333333300000000, 0x333333330000cccc, 0x5555555500000000, 0x5555555500004444], 6148914689804861440, 52428, 6148914689804878916, 3)

def group10_0States : List Position := (readCodes 7 0x254163153260250150040).map (stepNumber 0xffffffff0000cccc nodeState10)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group10_0 : verifiedNodes 0xffffffff0000cccc target 5 group10_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [3077], .cut 5 [1061, 1061], .cut 7 [], .cut 7 [], .cut 15 [3109], .cut 15 [3109, 3110], .cut 21 [3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound10 : excluded 0xffffffff0000cccc target 6 nodeState10 :=
  joinSelected (ps := (group10_0States ++ [])) (codes := (readCodes 78 0x9261c70a41c70e40e4000b8fb8f1e61c70001c79079070001e68238660870870c7087babbab0870e40870871e40871e60e60871c73c71c71cfc7aba7ba7c7a0e40ec0e42e41e63e61e6ba708708f0872871c70001c7a7aa7a000000a7a0e40f40e40001e6a7a1e61f6087fab087c66ba7fa7ba7bb7)) (by decide) (by decide) (by decide +kernel) (verified_append group10_0 (show verifiedNodes 0xffffffff0000cccc target 5 [] from True.intro))

def group9_1States : List Position := (readCodes 25 0x642542442a61961b51751351651551851451051b41741341641541841441041b31831a21921).map (stepNumber 0xffffffff0000cccc nodeState9)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group9_1 : verifiedNodes 0xffffffff0000cccc target 6 group9_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1060], .cut 2 [1061], .cut 7 [], .cut 1 [1060], .cut 8 [1061], .cut 1 [1060], .cut 8 [1061], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 1 [1060], .cut 8 [], .cut 1 [1060], .cut 8 [1061], .cut 5 [1060], .cut 1 [1060], .cut 5 [3108], .cut 5 [3108], .cut 1 [1060], .cut 1 [1060], .cut 7 [], .cut 4 [1059], .cut 4 [1059], .cut 4 [1059]] (by decide +kernel)

end Rowsffffffff0000cccch9

end SixInput128114
