import RowSlice0336

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group401_7States : List Position := (readCodes 2 0xd51951).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_7 : verifiedNodes 0xffffffffcccccccc target 8 group401_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084], .cut 16 [2084]] (by decide +kernel)

def nodeState611 : Position := ([0x44444444, 0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group611_0States : List Position := (readCodes 23 0x850b40a40940840b30a30930830b20720b10710310a10610210910510110810410010).map (stepNumber 0xffffffffcccccccc nodeState611)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group611_0 : verifiedNodes 0xffffffffcccccccc target 7 group611_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 26 [5], .cut 12 [5], .cut 26 [2117], .cut 12 [5], .cut 26 [2117], .cut 26 [], .cut 26 [5], .cut 26 [2117], .cut 36 [2112], .cut 27 [2053], .cut 12 [2053], .cut 35 [2117], .cut 1 [2053, 2150], .cut 33 [2117], .cut 34 [2117], .cut 34 [2117], .cut 33 [2117], .cut 8 [2117], .cut 133 [], .cut 69 [2117], .cut 8 [2117], .cut 26 [2117]] (by decide +kernel)

def nodeState612 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group612_0States : List Position := (readCodes 7 0xb40740340540840b10710).map (stepNumber 0xffffffffcccccccc nodeState612)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group612_0 : verifiedNodes 0xffffffffcccccccc target 6 group612_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1120], .cut 1 [69, 38, 1152], .cut 26 [5, 1120], .cut 1 [2117, 1126], .cut 1 [], .cut 1 [2117], .cut 1 [5, 1120]] (by decide +kernel)

def nodeState613 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group613_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState613)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group613_0 : verifiedNodes 0xffffffffcccccccc target 5 group613_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound613 : excluded 0xffffffffcccccccc target 6 nodeState613 :=
  joinSelected (ps := (group613_0States ++ [])) (codes := (readCodes 180 0x8649260c708769c08708792608786469c69c86669c1c7bab9261c7bab69c69c866926866bab087087866927866866087087bab9274d84dc92649c79769c7977979267974dc69c4dc4dc08708779728f2877970870874dc28f08fba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d82dc08708778f49748778f0870872dc4970971d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c84780792680780769c8070e4926d180a30870878078238078070870870a38230a31e60009078078668078070008071e6866c58a0f797a07807ba7807807797807a0fba780fc1778fc07807a7a80780778f807c17a7a817)) (by decide) (by decide) (by decide +kernel) (verified_append group613_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState614 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group614_0States : List Position := (readCodes 3 0x151360160).map (stepNumber 0xffffffffcccccccc nodeState614)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group614_0 : verifiedNodes 0xffffffffcccccccc target 5 group614_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 2150, 1120], .cut 18 [1088, 2150, 1120], .cut 1 [2117, 38, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound614 : excluded 0xffffffffcccccccc target 6 nodeState614 :=
  joinSelected (ps := (group614_0States ++ [])) (codes := (readCodes 64 0x82469c82369c1c71c769c86682386682392349c7977974dc4dc7977974dcba3797797a661d878f78f1d82dc78f78f2dc1d878f78f1d87877871d878f69c0a369c0e30a38230000a70a30a38667970a37972a378f0a378f4a300069c00069c087)) (by decide) (by decide) (by decide +kernel) (verified_append group614_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group612_1States : List Position := (readCodes 9 0xb41741541841b60760560860950).map (stepNumber 0xffffffffcccccccc nodeState612)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group612_1 : verifiedNodes 0xffffffffcccccccc target 6 group612_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1088, 2150], .cut 26 [5, 1120], .cut 27 [2117, 1126], .cut 18 [2117, 1121], .cut 18 [1088], .cut 12 [5, 1120], .cut 1 [2117, 1126], .cut 1 [2117, 3174], .cut 12 [5, 1120]] (by decide +kernel)

def nodeState615 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group615_0States : List Position := (readCodes 4 0xb41841b40740).map (stepNumber 0xffffffffcccccccc nodeState615)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group615_0 : verifiedNodes 0xffffffffcccccccc target 5 group615_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1120], .cut 16 [4, 1088, 102], .cut 67 [2050, 1094], .cut 20 [2050, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound615 : excluded 0xffffffffcccccccc target 6 nodeState615 :=
  joinSelected (ps := (group615_0States ++ [])) (codes := (readCodes 123 0xe469c69c0a3bb00a30a369c69c0e4bb00e30e669c1c7bab9261c7bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dcba70a30a37972ab7977970a3797ba72ab2a3ba70e6ba3797bab7977970e6797ba7bab2e61d89261d878f69c78f78f92678f1d869c1d80000a30a378f4b378f78f0a378f0004b34a31d80e61d878f4f678f78f0e678f1d84f61d878fba77871d87977871d8ba71d878f79778f0000001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group615_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState616 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group616_0States : List Position := (readCodes 1 0x350).map (stepNumber 0xffffffffcccccccc nodeState616)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group616_0 : verifiedNodes 0xffffffffcccccccc target 5 group616_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1088, 102]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound616 : excluded 0xffffffffcccccccc target 6 nodeState616 :=
  joinSelected (ps := (group616_0States ++ [])) (codes := (readCodes 46 0x69c82369c8631c71c769c86682386682392349c7977974dc823797797a23ba3797797a661d878f78f1d882378f78fc231d878f78f1d87877871d878f69c92669ce1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group616_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group612_2States : List Position := (readCodes 1 0x951).map (stepNumber 0xffffffffcccccccc nodeState612)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group612_2 : verifiedNodes 0xffffffffcccccccc target 6 group612_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 37, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound612 : excluded 0xffffffffcccccccc target 7 nodeState612 :=
  joinSelected (ps := (group612_0States ++ ([nodeState613] ++ ([nodeState614] ++ (group612_1States ++ ([nodeState615] ++ ([nodeState616] ++ (group612_2States ++ [])))))))) (codes := (readCodes 225 0x86492682482369c69c82392682386469c69c86669c1c7bab9261c7bab69c69c866926866bab823823866927866866823823bab9279234dc92649c79769c7977979267974dc69c4dc797823797c7aa2b82bc7a823823797a2b797ba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d878f82378fa7ac33833a7a82382378fc3378f1d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c69c0a39260a30a369c69c0e49260e30000000000000000a70a38660a30a30000a30008668662ab7977970a3ba70a30a37977972abba72a34b378f78f0a3a7a0a30a378f78f4b3a7a4a30000000c708769c08708700008700069c69c0000000000000000000878660870870000870008664d828f7972870874dc08708779708728f4dc08f49778f4870872dc08708778f0874972dc0970000001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group612_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState613] from ⟨nodeBound613, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState614] from ⟨nodeBound614, True.intro⟩) (verified_append group612_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState615] from ⟨nodeBound615, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState616] from ⟨nodeBound616, True.intro⟩) (verified_append group612_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group611_1States : List Position := (readCodes 1 0x550).map (stepNumber 0xffffffffcccccccc nodeState611)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group611_1 : verifiedNodes 0xffffffffcccccccc target 7 group611_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117]] (by decide +kernel)

def nodeState617 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

end Rowsffffffffcccccccch11

end SixInput128114
