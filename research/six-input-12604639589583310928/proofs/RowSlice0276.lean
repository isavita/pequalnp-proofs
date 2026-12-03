import RowSlice0275

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound259 : excluded 0xffffffffcccccccc target 6 nodeState259 :=
  joinSelected (ps := ([nodeState260] ++ [])) (codes := (readCodes 61 0x82469c82369c4d80870874d808786682308792669c1c71c7823a7a823e2b4d80874d808749c79779769c79782b82379708708f0872877974dcba779769c92669cfa00000874e40878666bb4e44a34a3797f97797ba778f1d81d878f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState260] from ⟨nodeBound260, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group258_1States : List Position := (readCodes 1 0x342).map (stepNumber 0xffffffffcccccccc nodeState258)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group258_1 : verifiedNodes 0xffffffffcccccccc target 6 group258_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3236, 38]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound258 : excluded 0xffffffffcccccccc target 7 nodeState258 :=
  joinSelected (ps := (group258_0States ++ ([nodeState259] ++ (group258_1States ++ [])))) (codes := (readCodes 46 0x8248238238634d80870874d8087866823087926a3a926f2e823a7a823e2b087fab087bbb926ba7926b2682382b823a2308708f0872877970004e44e4a7a000a7a000a7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group258_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState259] from ⟨nodeBound259, True.intro⟩) (verified_append group258_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group252_4States : List Position := (readCodes 7 0xa73973b63863b53853a43).map (stepNumber 0xffffffffcccccccc nodeState252)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group252_4 : verifiedNodes 0xffffffffcccccccc target 7 group252_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 38], .cut 6 [133, 38], .cut 6 [133, 38], .cut 48 [133, 38], .cut 48 [133, 38], .cut 73 [133], .cut 15 [133, 38]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound252 : excluded 0xffffffffcccccccc target 8 nodeState252 :=
  joinSelected (ps := (group252_0States ++ (group252_1States ++ ([nodeState253] ++ (group252_2States ++ ([nodeState255] ++ (group252_3States ++ ([nodeState258] ++ (group252_4States ++ []))))))))) (codes := (readCodes 186 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d80878230878669278668668238230879270874dc9264dc797b2e7977979267974dcb2e4dc797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287a7a926926000d36936000926926a7ad36d26000823823a7ac33833a7a823823000c33c23000087087a7a497497a7a087087000497497a7aba7ba7000797797000ba7ba7a7a7977974f40004f4000926926000000fa00000001c70000000000000870870004d84d80000870870004d84d80007977970004dc4dc0007977970004dc4dc000000000000a7aa7a000000000000a7aa7a0000004b3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group252_0 (verified_append group252_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState253] from ⟨nodeBound253, True.intro⟩) (verified_append group252_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState255] from ⟨nodeBound255, True.intro⟩) (verified_append group252_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState258] from ⟨nodeBound258, True.intro⟩) (verified_append group252_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))

def group1_4States : List Position := (readCodes 4 0xc32f61e61d61).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_4 : verifiedNodes 0xffffffffcccccccc target 8 group1_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133], .cut 37 [], .cut 74 [], .cut 3 [133]] (by decide +kernel)

def nodeState261 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group261_0States : List Position := (readCodes 13 0xc42f32b32732f31731e31d31531c31f30b30730).map (stepNumber 0xffffffffcccccccc nodeState261)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group261_0 : verifiedNodes 0xffffffffcccccccc target 7 group261_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3172], .cut 75 [3205], .cut 43 [3236], .cut 75 [133], .cut 7 [3236], .cut 7 [3236, 2181], .cut 0 [1124], .cut 7 [3236], .cut 76 [1124], .cut 1 [133, 2181], .cut 3 [133, 1157], .cut 3 [133, 1157], .cut 50 [133, 1157]] (by decide +kernel)

def nodeState262 : Position := ([0xcccc, 0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group262_0States : List Position := (readCodes 24 0x954454b43743a62962b42642842442042b32632832432b41741541841b40740340540840).map (stepNumber 0xffffffffcccccccc nodeState262)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group262_0 : verifiedNodes 0xffffffffcccccccc target 6 group262_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [133, 1124], .cut 4 [133, 1124], .cut 78 [1124], .cut 5 [1124, 1124], .cut 78 [1124], .cut 78 [133, 1157], .cut 9 [133, 2212], .cut 9 [133, 2212], .cut 55 [133, 1157], .cut 43 [3236, 1124], .cut 6 [133, 100, 1157], .cut 43 [3236, 1124], .cut 6 [133, 3172, 1157], .cut 6 [133], .cut 6 [133, 1157], .cut 6 [133, 1124], .cut 3 [133, 2149, 1190], .cut 6 [133, 3172, 1157], .cut 45 [133, 1124], .cut 77 [133], .cut 1 [133, 2148, 1190], .cut 8 [133, 1157], .cut 1 [133, 1157, 1157], .cut 1 [133, 1157, 1157]] (by decide +kernel)

def nodeState263 : Position := ([0xcccc, 0xcccccccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group263_0States : List Position := (readCodes 8 0x731531831b30730330530830).map (stepNumber 0xffffffffcccccccc nodeState263)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group263_0 : verifiedNodes 0xffffffffcccccccc target 5 group263_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [133, 1124, 2144], .cut 4 [133, 1124, 2144], .cut 51 [1124, 2115], .cut 5 [1124, 1124, 2144], .cut 51 [1124, 2115], .cut 51 [133, 1157, 2148], .cut 9 [133, 2212], .cut 9 [133, 2212, 1127]] (by decide +kernel)

def nodeState264 : Position := ([0xcccc, 0xffffff00cccccc, 0xccc0ccc00000000, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094016970752, 3435973836, 922126094231669964, 3)

def group264_0States : List Position := (readCodes 1 0x342).map (stepNumber 0xffffffffcccccccc nodeState264)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group264_0 : verifiedNodes 0xffffffffcccccccc target 4 group264_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [133, 1157, 135, 1190, 2208]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound264 : excluded 0xffffffffcccccccc target 5 nodeState264 :=
  joinSelected (ps := (group264_0States ++ [])) (codes := (readCodes 38 0x4980870870c71c73c71c71cf08708f0878174e31c74a31c70000874a30878231c749c1c74dc0874dc08769779779791785c4dc6a34a34dc0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group264_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound263 : excluded 0xffffffffcccccccc target 6 nodeState263 :=
  joinSelected (ps := (group263_0States ++ ([nodeState264] ++ []))) (codes := (readCodes 60 0x8641c71c78233cf3c78231c71c78643cf1cf92708708782386608f82308708792786686687a8237974dce3b7974dc8234dc87ae3b87a0000009174a38239174a30004a30008238230000000001d88231d81d80001d80008233d8)) (by decide) (by decide) (by decide +kernel) (verified_append group263_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState264] from ⟨nodeBound264, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group262_1States : List Position := (readCodes 4 0xb64864a54654).map (stepNumber 0xffffffffcccccccc nodeState262)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group262_1 : verifiedNodes 0xffffffffcccccccc target 6 group262_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [133, 1157], .cut 16 [100, 1124, 1124], .cut 79 [133, 1157], .cut 42 [133, 2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound262 : excluded 0xffffffffcccccccc target 7 nodeState262 :=
  joinSelected (ps := (group262_0States ++ ([nodeState263] ++ (group262_1States ++ [])))) (codes := (readCodes 135 0x8649268248231c71c78239268238641c71c70001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000000000000823823ba7000b274d869c4980871c708708769c0874d81c70c708782308786692786686682382308792708700000008f4dc1c71c700069c49c0001c71c74dc69c4dc4dc8234dc87ae3b87a87a8238234dce3b4dc000ba77974dc0007974dcba74dc0000000000000870874dc0004dc4dc087087000000697000000b974a3ba7b974a30004a3000ba7ba70000000001d8ba71d81d80001d8000ba73d8)) (by decide) (by decide) (by decide +kernel) (verified_append group262_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState263] from ⟨nodeBound263, True.intro⟩) (verified_append group262_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group261_1States : List Position := (readCodes 25 0xd53c53853f43b43e43d43c43843f62b62e62d62c62862f52e52a52d52952c52f42e42a42d42).map (stepNumber 0xffffffffcccccccc nodeState261)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group261_1 : verifiedNodes 0xffffffffcccccccc target 7 group261_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [100], .cut 8 [133, 1157], .cut 8 [133, 1157], .cut 75 [133], .cut 1 [133, 1157], .cut 1 [133, 1157], .cut 1 [133, 1157], .cut 40 [133, 1157], .cut 40 [133, 1157], .cut 1 [133, 1157], .cut 41 [133, 1157], .cut 41 [133, 1157], .cut 83 [133], .cut 56 [133, 1157], .cut 42 [133], .cut 80 [100], .cut 6 [133, 100], .cut 43 [3236], .cut 13 [133, 1157], .cut 43 [3236], .cut 6 [133, 3172], .cut 43 [3236], .cut 1 [133], .cut 1 [133, 1157], .cut 1 [133, 1157]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
