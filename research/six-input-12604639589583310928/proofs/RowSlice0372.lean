import RowSlice0371

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group794_0States : List Position := (readCodes 7 0xb40740340540840b10710).map (stepNumber 0xffffffffcccccccc nodeState794)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group794_0 : verifiedNodes 0xffffffffcccccccc target 6 group794_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1120], .cut 1 [69, 38, 1152], .cut 26 [5, 1120], .cut 1 [2117, 1126], .cut 1 [], .cut 1 [2117], .cut 1 [5, 1120]] (by decide +kernel)

def nodeState795 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group795_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState795)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group795_0 : verifiedNodes 0xffffffffcccccccc target 5 group795_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound795 : excluded 0xffffffffcccccccc target 6 nodeState795 :=
  joinSelected (ps := (group795_0States ++ [])) (codes := (readCodes 180 0x8649260c708769c08708792608786469c69c86669c1c7bab9261c7bab69c69c866926866bab087087866927866866087087bab9274d84dc92649c79769c7977979267974dc69c4dc4dc08708779728f2877970870874dc28f08fba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d82dc08708778f49748778f0870872dc4970971d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c84780792680780769c8070e4926d180a30870878078238078070870870a38230a31e60009078078668078070008071e6866c58a0f797a07807ba7807807797807a0fba780fc1778fc07807a7a80780778f807c17a7a817)) (by decide) (by decide) (by decide +kernel) (verified_append group795_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState796 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group796_0States : List Position := (readCodes 3 0x151360160).map (stepNumber 0xffffffffcccccccc nodeState796)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group796_0 : verifiedNodes 0xffffffffcccccccc target 5 group796_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 2150, 1120], .cut 18 [1088, 2150, 1120], .cut 1 [2117, 38, 1152, 1160]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound796 : excluded 0xffffffffcccccccc target 6 nodeState796 :=
  joinSelected (ps := (group796_0States ++ [])) (codes := (readCodes 64 0x82469c82369c1c71c769c86682386682392349c7977974dc4dc7977974dcba3797797a661d878f78f1d82dc78f78f2dc1d878f78f1d87877871d878f69c0a369c0e30a38230000a70a30a38667970a37972a378f0a378f4a300069c00069c087)) (by decide) (by decide) (by decide +kernel) (verified_append group796_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group794_1States : List Position := (readCodes 9 0xb41741541841b60760560860950).map (stepNumber 0xffffffffcccccccc nodeState794)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group794_1 : verifiedNodes 0xffffffffcccccccc target 6 group794_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1088, 2150], .cut 26 [5, 1120], .cut 27 [2117, 1126], .cut 18 [2117, 1121], .cut 18 [1088], .cut 12 [5, 1120], .cut 1 [2117, 1126], .cut 1 [2117, 3174], .cut 12 [5, 1120]] (by decide +kernel)

def nodeState797 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group797_0States : List Position := (readCodes 4 0xb41841b40740).map (stepNumber 0xffffffffcccccccc nodeState797)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group797_0 : verifiedNodes 0xffffffffcccccccc target 5 group797_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1120], .cut 16 [4, 1088, 102], .cut 67 [2050, 1094], .cut 20 [2050, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound797 : excluded 0xffffffffcccccccc target 6 nodeState797 :=
  joinSelected (ps := (group797_0States ++ [])) (codes := (readCodes 123 0xe469c69c0a3bb00a30a369c69c0e4bb00e30e669c1c7bab9261c7bab69c69c0e6926f1cbab0a30a30e69270e60e60a30a3bab9279234dc92649c79769c7977979267974dc69c4dcba70a30a37972ab7977970a3797ba72ab2a3ba70e6ba3797bab7977970e6797ba7bab2e61d89261d878f69c78f78f92678f1d869c1d80000a30a378f4b378f78f0a378f0004b34a31d80e61d878f4f678f78f0e678f1d84f61d878fba77871d87977871d8ba71d878f79778f0000001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group797_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState798 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group798_0States : List Position := (readCodes 1 0x350).map (stepNumber 0xffffffffcccccccc nodeState798)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group798_0 : verifiedNodes 0xffffffffcccccccc target 5 group798_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1088, 102]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound798 : excluded 0xffffffffcccccccc target 6 nodeState798 :=
  joinSelected (ps := (group798_0States ++ [])) (codes := (readCodes 46 0x69c82369c8631c71c769c86682386682392349c7977974dc823797797a23ba3797797a661d878f78f1d882378f78fc231d878f78f1d87877871d878f69c92669ce1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group798_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group794_2States : List Position := (readCodes 1 0x951).map (stepNumber 0xffffffffcccccccc nodeState794)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group794_2 : verifiedNodes 0xffffffffcccccccc target 6 group794_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 37, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound794 : excluded 0xffffffffcccccccc target 7 nodeState794 :=
  joinSelected (ps := (group794_0States ++ ([nodeState795] ++ ([nodeState796] ++ (group794_1States ++ ([nodeState797] ++ ([nodeState798] ++ (group794_2States ++ [])))))))) (codes := (readCodes 201 0x86492682482369c69c82392682386469c69c86669c1c7bab9261c7bab69c69c866926866bab823823866927866866823823bab9279234dc92649c79769c7977979267974dc69c4dc797823797c7aa2b82bc7a823823797a2b797ba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d878f82378fa7ac33833a7a82382378fc3378f1d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c69c0a39260a30a369c69c0e49260e30000000000000000a70a38660a30a30000a30008668660000000c708769c08708700008700069c69c0000000000000000000878660870870000870008664d828f7972870874dc08708779708728f4dc08f49778f4870872dc08708778f0874972dc0970000001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group794_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState795] from ⟨nodeBound795, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState796] from ⟨nodeBound796, True.intro⟩) (verified_append group794_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState797] from ⟨nodeBound797, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState798] from ⟨nodeBound798, True.intro⟩) (verified_append group794_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def nodeState799 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group799_0States : List Position := (readCodes 3 0x250150050).map (stepNumber 0xffffffffcccccccc nodeState799)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group799_0 : verifiedNodes 0xffffffffcccccccc target 6 group799_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 1 [1093], .cut 36 [2112]] (by decide +kernel)

def nodeState800 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound800 : excluded 0xffffffffcccccccc target 6 nodeState800 :=
  joinSelected (ps := []) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c92669c92682392708708786649c7977974dc4dc7977974dcba7797797ba77974dc4dc7971d878f78f1d82dc78f78f2dc1d878f78f1d878f2dc2dc78f7877871d878f69c0a3d18d180a38231e60a39079070a31e61e60a38078077970a37972a378f0a378f4a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group799_1States : List Position := (readCodes 5 0x351051341370170).map (stepNumber 0xffffffffcccccccc nodeState799)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group799_1 : verifiedNodes 0xffffffffcccccccc target 6 group799_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093], .cut 18 [1088], .cut 12 [5, 1120], .cut 12 [5], .cut 1 [2117, 3174]] (by decide +kernel)

def nodeState801 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

end Rowsffffffffcccccccch11

end SixInput128114
