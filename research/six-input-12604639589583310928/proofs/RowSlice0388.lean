import RowSlice0387

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group895_2States : List Position := (readCodes 7 0xb75a75975875b65a65665).map (stepNumber 0xffffffffcccccccc nodeState895)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group895_2 : verifiedNodes 0xffffffffcccccccc target 7 group895_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5], .cut 16 [4, 1091], .cut 1 [5], .cut 79 [5], .cut 27 [2053], .cut 27 [2053], .cut 55 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound895 : excluded 0xffffffffcccccccc target 8 nodeState895 :=
  joinSelected (ps := (group895_0States ++ (group895_1States ++ ([nodeState896] ++ (group895_2States ++ []))))) (codes := (readCodes 132 0x864926824823bb0823823926823864bb0863000926926000b2eb2e000926926000b2eb2e0008238230000000000008238230000000004d8e3a4d8087926087087e3a0874d89264d808782308786692786686682382308792708700000028f4dc9264dc000b2eb2e0009269264dcb2e4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970000870874dc0004dc78f00078f1d80001d81d80001d878f00078f3f00003f00e40000e40e40000e43f00003f0000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group895_0 (verified_append group895_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState896] from ⟨nodeBound896, True.intro⟩) (verified_append group895_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group776_5States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_5 : verifiedNodes 0xffffffffcccccccc target 8 group776_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5]] (by decide +kernel)

def nodeState899 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group899_0States : List Position := (readCodes 3 0x840440040).map (stepNumber 0xffffffffcccccccc nodeState899)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group899_0 : verifiedNodes 0xffffffffcccccccc target 7 group899_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [], .cut 26 [5], .cut 26 [3139]] (by decide +kernel)

def nodeState900 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f004c444c44, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880404522880068, 1145324612, 1080880403444665344, 1)

def group900_0States : List Position := (readCodes 4 0x730630530430).map (stepNumber 0xffffffffcccccccc nodeState900)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group900_0 : verifiedNodes 0xffffffffcccccccc target 6 group900_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5], .cut 50 [1093], .cut 12 [2053], .cut 50 [3141]] (by decide +kernel)

def nodeState901 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f004c444c44, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound901 : excluded 0xffffffffcccccccc target 6 nodeState901 :=
  joinSelected (ps := []) (codes := (readCodes 65 0x69c82369c8634d80870872cf8230870879231c71c769c926a2b823a2b8230874d80874d849c79779769c823797797b2708708f087287ba77977974dc1d878f78f1d882378f78fc230870970874871d878f78f1d87877871d878f69c926d18d180e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group900_1States : List Position := (readCodes 25 0x963863b53a53953853b43a43943843b62862a52952a42942732632532432731631531431950).map (stepNumber 0xffffffffcccccccc nodeState900)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group900_1 : verifiedNodes 0xffffffffcccccccc target 6 group900_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 3139, 1025], .cut 130 [133], .cut 177 [2052], .cut 130 [3205], .cut 177 [4], .cut 8 [], .cut 80 [4, 1120], .cut 8 [], .cut 50 [5, 1120], .cut 38 [5], .cut 8 [5, 3172, 1025], .cut 1 [5, 3172, 1025], .cut 40 [5, 3172, 1025], .cut 41 [5, 3172, 1025], .cut 77 [2053], .cut 8 [3139], .cut 50 [5, 1120], .cut 26 [5], .cut 8 [], .cut 1 [], .cut 16 [4, 3139, 1025], .cut 1 [5, 3172, 1025], .cut 1 [], .cut 26 [5], .cut 56 [1026]] (by decide +kernel)

def group900_2States : List Position := (readCodes 2 0xb63a63).map (stepNumber 0xffffffffcccccccc nodeState900)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group900_2 : verifiedNodes 0xffffffffcccccccc target 6 group900_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2050], .cut 26 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound900 : excluded 0xffffffffcccccccc target 7 nodeState900 :=
  joinSelected (ps := (group900_0States ++ ([nodeState901] ++ (group900_1States ++ (group900_2States ++ []))))) (codes := (readCodes 243 0x86492682482369c69c82392682386469c69c4d869c4d808792608708769c0874d89262cf08782308786692786686682382308792708700069c1c70009261c700069c69c000926926000a2ba2b000823823000a2ba2b0008238230000870870004d84d80000870870004d84d800092649c79769c79779792679700069c69c797823797000a2ba2b000823823797a2b79779708708700028f08f00008708779728f287ba7000ba7797000797797000797ba70004dc1d89261d878f69c78f78f92678f1d869c1d878f82378fa7ac33833a7a82382378fc3378f78f0870872dc4970972dc08708778f4974871d80001d878f00078f78f00078f1d80001d878fba77871d87977871d8ba71d878f79778f0e469c69c2ab9269262ab69c69c0e4926fa00000001e61e80870870e48660e40e40870871e88661e40e4000b8f2ab000b8f2ab0002ab0e40000e42ab7977970e4ba70e40e47977972abba7ba74f478f78f0e4a7a0e40e478f78f4f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group900_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState901] from ⟨nodeBound901, True.intro⟩) (verified_append group900_1 (verified_append group900_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group899_1States : List Position := (readCodes 25 0x864b54754b73873a63963943543742642542442741641541441b40740340a40640240940540).map (stepNumber 0xffffffffcccccccc nodeState899)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group899_1 : verifiedNodes 0xffffffffcccccccc target 7 group899_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [3139], .cut 38 [5], .cut 26 [5], .cut 26 [5], .cut 38 [5], .cut 26 [3139], .cut 38 [5], .cut 26 [3139], .cut 12 [5], .cut 9 [5], .cut 12 [5], .cut 9 [5], .cut 3 [5, 101], .cut 103 [5], .cut 3 [5, 2149], .cut 6 [5, 3172], .cut 1 [5, 1124], .cut 38 [5], .cut 1 [5, 3172], .cut 40 [5, 3172], .cut 41 [5, 3172], .cut 77 [2053], .cut 50 [5], .cut 1 [5, 100], .cut 1 [5]] (by decide +kernel)

def group899_2States : List Position := (readCodes 7 0xb74a74974874b64a64964).map (stepNumber 0xffffffffcccccccc nodeState899)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group899_2 : verifiedNodes 0xffffffffcccccccc target 7 group899_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 3139], .cut 1 [5, 3172], .cut 1 [5], .cut 26 [5], .cut 104 [2053], .cut 46 [3232], .cut 26 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound899 : excluded 0xffffffffcccccccc target 8 nodeState899 :=
  joinSelected (ps := (group899_0States ++ ([nodeState900] ++ (group899_1States ++ (group899_2States ++ []))))) (codes := (readCodes 126 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d8087823087866927866866823823087927087000e3ae3a000926926000e3ae3a000926926000a2ba2b000823823000a2ba2b00082382300000028f000926926797b2e797797926797000b2eb26797823797000a2ba2b000823823797a2b7970000004dc78f00078f2dc0002dc2dc0002dc78f00078f0e40000e42ec0002ec2ec0002ec0e40000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group899_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState900] from ⟨nodeBound900, True.intro⟩) (verified_append group899_1 (verified_append group899_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group776_6States : List Position := (readCodes 5 0xc63f53e53d53c53).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_6 : verifiedNodes 0xffffffffcccccccc target 8 group776_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5], .cut 1 [5], .cut 40 [5], .cut 1 [5], .cut 41 [5]] (by decide +kernel)

def nodeState902 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group902_0States : List Position := (readCodes 16 0x564b73773b63663772672572472771671571471b70770370).map (stepNumber 0xffffffffcccccccc nodeState902)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group902_0 : verifiedNodes 0xffffffffcccccccc target 7 group902_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [3077], .cut 154 [], .cut 56 [3077], .cut 8 [5], .cut 36 [3232], .cut 35 [], .cut 36 [3232], .cut 3 [5, 37], .cut 45 [2053], .cut 3 [5, 2085], .cut 108 [5], .cut 56 [5], .cut 106 [2053], .cut 1 [5, 3108], .cut 106 [2053], .cut 27 [2053, 3108]] (by decide +kernel)

def nodeState903 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group903_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState903)

end Rowsffffffffcccccccch11

end SixInput128114
