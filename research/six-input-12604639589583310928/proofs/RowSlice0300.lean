import RowSlice0299

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group351_4States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_4 : verifiedNodes 0xffffffffcccccccc target 8 group351_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1093]] (by decide +kernel)

def nodeState391 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group391_0States : List Position := (readCodes 25 0x963863b53753353b43743b72872a62962752652552452932532731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState391)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group391_0 : verifiedNodes 0xffffffffcccccccc target 7 group391_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1093], .cut 50 [1093], .cut 12 [1093], .cut 9 [1093], .cut 3 [68, 1126], .cut 103 [3141], .cut 3 [2116, 1126], .cut 6 [3139, 1126], .cut 1 [1093, 1124], .cut 38 [1093], .cut 8 [3139], .cut 162 [1093], .cut 8 [3139], .cut 50 [1093], .cut 1 [3139, 1126], .cut 40 [3139, 1126], .cut 41 [3139, 1126], .cut 135 [1122], .cut 50 [1093], .cut 1 [67, 1126], .cut 50 [2117], .cut 50 [2117], .cut 65 [1122], .cut 1 [1093], .cut 16 [1060, 3139]] (by decide +kernel)

def group391_1States : List Position := (readCodes 14 0xb65a65965865a64964b54754b73a73973873b63a63).map (stepNumber 0xffffffffcccccccc nodeState391)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group391_1 : verifiedNodes 0xffffffffcccccccc target 7 group391_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3139, 1126], .cut 1 [1093], .cut 26 [1093], .cut 104 [1093], .cut 46 [1093], .cut 26 [1093], .cut 1 [2117, 3172], .cut 65 [1122], .cut 24 [3139, 1126], .cut 25 [3139, 1126], .cut 1 [65, 3172], .cut 24 [3139, 1126], .cut 25 [1093, 3172], .cut 1 [3139, 2146]] (by decide +kernel)

def nodeState392 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group392_0States : List Position := (readCodes 4 0x343243143043).map (stepNumber 0xffffffffcccccccc nodeState392)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group392_0 : verifiedNodes 0xffffffffcccccccc target 6 group392_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2], .cut 104 [1093], .cut 26 [5], .cut 56 [2050]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound392 : excluded 0xffffffffcccccccc target 7 nodeState392 :=
  joinSelected (ps := (group392_0States ++ [])) (codes := (readCodes 29 0x8648238238641c78238648238640874d80874d8000000000000ba7797797ba71d878f78f1d8b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group392_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group391_2States : List Position := (readCodes 3 0xb75a75975).map (stepNumber 0xffffffffcccccccc nodeState391)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group391_2 : verifiedNodes 0xffffffffcccccccc target 7 group391_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [3139], .cut 36 [3139], .cut 72 [3139]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound391 : excluded 0xffffffffcccccccc target 8 nodeState391 :=
  joinSelected (ps := (group391_0States ++ (group391_1States ++ ([nodeState392] ++ (group391_2States ++ []))))) (codes := (readCodes 156 0x8649268248231c71c78239268238641c71c70001c71c70009269260001c71c70009269260008238230009279270008238230009279274d869c4980871c708708769c0874d81c70c708782308700092792700082382308792708700000086600069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b00082382300000000000000028f0001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b797ba7000ba7797000797797000797ba7000ba70000004dc78f00078f2dc0002dc2dc0002dc78f00078f0a30000a32ab0002ab2ab0002ab0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group391_0 (verified_append group391_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState392] from ⟨nodeBound392, True.intro⟩) (verified_append group391_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group351_5States : List Position := (readCodes 13 0xc62f52e52d52c52f42742e42642d42542c42442).map (stepNumber 0xffffffffcccccccc nodeState351)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group351_5 : verifiedNodes 0xffffffffcccccccc target 8 group351_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 50 [1093], .cut 9 [], .cut 9 [1093], .cut 8 [], .cut 8 [1093], .cut 9 [], .cut 65 [], .cut 1 [1093], .cut 1 [1093], .cut 40 [1093], .cut 1 [1093], .cut 41 [1093]] (by decide +kernel)

def nodeState393 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0fcccccccc, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group393_0States : List Position := (readCodes 25 0x773373673573873473073763563a53953b43743b72772b62662771671571471770670570470).map (stepNumber 0xffffffffcccccccc nodeState393)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group393_0 : verifiedNodes 0xffffffffcccccccc target 7 group393_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 136 [1093], .cut 36 [1093], .cut 155 [2144], .cut 36 [1093], .cut 3 [4, 1126], .cut 45 [1093], .cut 3 [2052, 1126], .cut 108 [1093], .cut 56 [1093], .cut 106 [1093], .cut 1 [1093, 3108], .cut 106 [1093], .cut 1 [2117, 1060], .cut 65 [1027], .cut 24 [1093, 1060], .cut 25 [1093, 1060], .cut 27 [1093, 3108], .cut 17 [1120], .cut 17 [3170], .cut 17 [3170], .cut 106 [1093], .cut 27 [1093], .cut 46 [1093], .cut 27 [1093], .cut 27 [1093]] (by decide +kernel)

def group393_1States : List Position := (readCodes 5 0xb54a54954854b73).map (stepNumber 0xffffffffcccccccc nodeState393)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group393_1 : verifiedNodes 0xffffffffcccccccc target 7 group393_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [1093], .cut 1 [65, 1060], .cut 24 [1093, 1060], .cut 25 [1093, 1060], .cut 1 [2113, 1060]] (by decide +kernel)

def nodeState394 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050544444444, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 361700865251492932, 1085102595754478796, 6148914690950186052, 0)

def group394_0States : List Position := (readCodes 1 0x373).map (stepNumber 0xffffffffcccccccc nodeState394)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group394_0 : verifiedNodes 0xffffffffcccccccc target 6 group394_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [3168]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound394 : excluded 0xffffffffcccccccc target 7 nodeState394 :=
  joinSelected (ps := (group394_0States ++ [])) (codes := (readCodes 31 0xb2ea6c823823a6c8648238238640001c78238648238640874d80874d8ba7797797ba71d878f78f1d8b8fb8f0a30e4)) (by decide) (by decide) (by decide +kernel) (verified_append group394_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group393_2States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xffffffffcccccccc nodeState393)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group393_2 : verifiedNodes 0xffffffffcccccccc target 7 group393_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2144], .cut 36 [2144], .cut 72 [1120]] (by decide +kernel)

def nodeState395 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x50f050f44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 364515657977185484, 1085102595754478796, 6196766167144350924, 0)

def group395_0States : List Position := (readCodes 24 0xb63a63963863b53a53953853b43a43943843732632532432731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState395)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group395_0 : verifiedNodes 0xffffffffcccccccc target 6 group395_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5], .cut 36 [1093], .cut 8 [2053], .cut 36 [3141], .cut 130 [133], .cut 131 [2052], .cut 130 [3205], .cut 131 [4], .cut 8 [], .cut 163 [1093, 32], .cut 8 [], .cut 9 [3], .cut 56 [2], .cut 27 [1093], .cut 27 [2117], .cut 56 [2050], .cut 1 [65], .cut 16 [1060, 1059, 1], .cut 25 [1093, 1060, 1], .cut 1 [2113], .cut 56 [1093, 32], .cut 8 [1027], .cut 8 [2051], .cut 36 [1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound395 : excluded 0xffffffffcccccccc target 7 nodeState395 :=
  joinSelected (ps := (group395_0States ++ [])) (codes := (readCodes 84 0x8649268248231c71c78239268238641c71c70001c71c70009263cf0001c71c7000926926000823823000927927000823823000927927000087087000a6e866000087087000a6ea6eba70004dc797000797797000797ba7000ba72dc0002dc78f00078f78f00078f2dc0002dc2ec000b8f0a3000b8f0a30000a32ec0002ec)) (by decide) (by decide) (by decide +kernel) (verified_append group395_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group393_3States : List Position := (readCodes 17 0xb76776775675575475b74774374a74674274974574174874474).map (stepNumber 0xffffffffcccccccc nodeState393)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group393_3 : verifiedNodes 0xffffffffcccccccc target 7 group393_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [1027], .cut 106 [1093], .cut 36 [], .cut 36 [1093], .cut 36 [2144], .cut 36 [2144], .cut 65 [1027], .cut 36 [2144], .cut 36 [1093], .cut 36 [1093], .cut 65 [1027], .cut 1 [1093], .cut 1 [1093, 1060], .cut 1 [1093], .cut 16 [1060, 1059], .cut 1 [2051, 1126], .cut 56 [1093]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
