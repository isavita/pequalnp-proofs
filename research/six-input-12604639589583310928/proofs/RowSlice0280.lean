import RowSlice0279

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group280_2States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState280)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group280_2 : verifiedNodes 0xffffffffcccccccc target 7 group280_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [133], .cut 16 [100, 1091], .cut 1 [133], .cut 79 [133], .cut 27 [133], .cut 27 [133], .cut 55 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound280 : excluded 0xffffffffcccccccc target 8 nodeState280 :=
  joinSelected (ps := (group280_0States ++ (group280_1States ++ ([nodeState281] ++ (group280_2States ++ []))))) (codes := (readCodes 132 0x8649268248231c71c78239268238641c71c70001c71c70003cf3cf0001c71c70003cf3cf0008238230000000000008238230000000004d869c4980871c708708769c0874d81c70c708782308786692786686682382308792708700000028f4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc000000000a7a000a7aa7a000a7a0000000000000000004b30004b34b30004b3000000000000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group280_0 (verified_append group280_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState281] from ⟨nodeBound281, True.intro⟩) (verified_append group280_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group1_7States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group1_7 : verifiedNodes 0xffffffffcccccccc target 8 group1_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133]] (by decide +kernel)

def nodeState284 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group284_0States : List Position := (readCodes 3 0x840440040).map (stepNumber 0xffffffffcccccccc nodeState284)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group284_0 : verifiedNodes 0xffffffffcccccccc target 7 group284_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [], .cut 6 [133], .cut 6 [3139]] (by decide +kernel)

def nodeState285 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444714700, 52428, 1080880403444665344, 1)

def group285_0States : List Position := (readCodes 5 0x840730630530430).map (stepNumber 0xffffffffcccccccc nodeState285)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group285_0 : verifiedNodes 0xffffffffcccccccc target 6 group285_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133], .cut 50 [1093], .cut 12 [2181], .cut 50 [3141], .cut 12 [133, 3172, 1025]] (by decide +kernel)

def nodeState286 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group286_0States : List Position := (readCodes 1 0x20).map (stepNumber 0xffffffffcccccccc nodeState286)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group286_0 : verifiedNodes 0xffffffffcccccccc target 5 group286_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound286 : excluded 0xffffffffcccccccc target 6 nodeState286 :=
  joinSelected (ps := (group286_0States ++ [])) (codes := (readCodes 81 0xd181c7d171c74980870870c7087d178230872eb1c72ab1c7823d17823d178661c7b8f1c77a0b8fd17907907087497087b8fb8f4b30a3b8f1c73c71c71cf797a2bd1779708708f0872877972ab0ab797b87b874dcb8f1c729c1c72dc917917823d1708749708768f2dc4a32ab2dc78f78fb8f0000dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group286_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState287 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group287_0States : List Position := (readCodes 2 0x232031).map (stepNumber 0xffffffffcccccccc nodeState287)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group287_0 : verifiedNodes 0xffffffffcccccccc target 5 group287_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1094], .cut 3 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound287 : excluded 0xffffffffcccccccc target 6 nodeState287 :=
  joinSelected (ps := (group287_0States ++ [])) (codes := (readCodes 65 0x1c78231c78634980870870c78230870879231c77a01c77a0a2b823a2b8230874970874971c73c71c71cf823797797b2708708f0872877970004dc7971c729c1c72dc8232dc2dcc2308749708768f78f78f2dc0000dc797ba77971c7d171c7d182ab)) (by decide) (by decide) (by decide +kernel) (verified_append group287_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group285_1States : List Position := (readCodes 25 0xa52952a42942732a32632232932532432a61961b41841b31731631531831431031a21921950).map (stepNumber 0xffffffffcccccccc nodeState285)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group285_1 : verifiedNodes 0xffffffffcccccccc target 6 group285_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 3139, 1025], .cut 75 [133, 1120], .cut 3 [133, 3172, 1025], .cut 6 [133], .cut 6 [133], .cut 6 [133, 3172, 1025], .cut 50 [1092], .cut 6 [3205], .cut 6 [3139], .cut 6 [3139, 166, 1056], .cut 6 [133, 3172, 1025], .cut 6 [133, 3172, 1025], .cut 95 [133, 1120], .cut 15 [133, 3172, 1025], .cut 3 [], .cut 4 [1091], .cut 55 [133, 3200], .cut 3 [], .cut 3 [], .cut 3 [133, 3172, 1025], .cut 3 [133, 3172, 1025], .cut 38 [133], .cut 8 [133, 3172, 1025], .cut 1 [133, 3172, 1025], .cut 40 [133, 3172, 1025]] (by decide +kernel)

def group285_2States : List Position := (readCodes 14 0xb63a63963863b53a53953853b43a43943843b62862).map (stepNumber 0xffffffffcccccccc nodeState285)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group285_2 : verifiedNodes 0xffffffffcccccccc target 6 group285_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 3172, 1025], .cut 77 [133], .cut 3 [3139], .cut 50 [133, 1120], .cut 6 [133], .cut 3 [67], .cut 1 [], .cut 16 [100, 3139, 1025], .cut 1 [133, 3172, 1025], .cut 1 [], .cut 18 [128], .cut 46 [2176], .cut 46 [128], .cut 18 [2176]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound285 : excluded 0xffffffffcccccccc target 7 nodeState285 :=
  joinSelected (ps := (group285_0States ++ ([nodeState286] ++ ([nodeState287] ++ (group285_1States ++ (group285_2States ++ [])))))) (codes := (readCodes 243 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c70878230878669278668668238230879270870001c71c70007a07a00001c71c70007a07a0000a2ba2b000823823000a2ba2b0008238230000870870004974970000870870004974970001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b79779708708700028f08f00008708779728f2877970007970000000000000004dc7970007972dc1c71c700069c29c0001c71c72dc69c2dc2dc8232dca7ac33833a7a8238232dcc332dc0000870872dc4974972dc08708700049768f00000078f2dc00078f2dc0002dc0000000002dcba70dc000797797000ba7ba72dc7977972ec1c71c72ab9269262ab1c71c72ec926fa0000000d170000870872ab8668662ab0870870008668664b3000b8f2ab000b8f2ab0002ab4b30004b32ab7977974b3ba7f974b37977972abba7ba74b32dc2dc2aba7a2ab2ab2dc2dc4b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group285_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState286] from ⟨nodeBound286, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState287] from ⟨nodeBound287, True.intro⟩) (verified_append group285_1 (verified_append group285_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group284_1States : List Position := (readCodes 25 0x873a63963943543b42742342642542842442042741641541441b40740340a40640240940540).map (stepNumber 0xffffffffcccccccc nodeState284)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group284_1 : verifiedNodes 0xffffffffcccccccc target 7 group284_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [3139], .cut 38 [133], .cut 6 [133], .cut 6 [133], .cut 6 [133, 3172], .cut 6 [3139], .cut 6 [133, 3172], .cut 6 [3139], .cut 12 [133], .cut 9 [133], .cut 12 [133], .cut 9 [133], .cut 3 [133, 101], .cut 3 [133, 101], .cut 6 [133, 3172], .cut 103 [133], .cut 3 [133, 2149], .cut 6 [133, 3172], .cut 6 [133, 3172], .cut 6 [133, 3172], .cut 1 [133, 1124], .cut 38 [133], .cut 1 [133, 3172], .cut 40 [133, 3172], .cut 41 [133, 3172]] (by decide +kernel)

def group284_2States : List Position := (readCodes 11 0xb74a74974874b64a64964864b54754b73).map (stepNumber 0xffffffffcccccccc nodeState284)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group284_2 : verifiedNodes 0xffffffffcccccccc target 7 group284_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [133], .cut 50 [133], .cut 1 [133, 100], .cut 1 [133], .cut 16 [100, 3139], .cut 1 [133, 3172], .cut 1 [133], .cut 26 [133], .cut 104 [133], .cut 46 [133], .cut 26 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound284 : excluded 0xffffffffcccccccc target 8 nodeState284 :=
  joinSelected (ps := (group284_0States ++ ([nodeState285] ++ (group284_1States ++ (group284_2States ++ []))))) (codes := (readCodes 126 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c708782308786692786686682382308792708700069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b00082382300000028f0001c71c77973cf3c77971c71c70003cf1cf797823797000a2ba2b000823823797a2b7970000004dc000000000a7a000a7aa7a000a7a0000000004b30004b36bb0006bb6bb0006bb4b30004b3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group284_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState285] from ⟨nodeBound285, True.intro⟩) (verified_append group284_1 (verified_append group284_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

end Rowsffffffffcccccccch11

end SixInput128114
