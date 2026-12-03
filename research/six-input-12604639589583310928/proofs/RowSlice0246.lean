import RowSlice0245

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group64_0 : verifiedNodes 0xffffffffcccccccc target 5 group64_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1120]] (by decide +kernel)

def nodeState65 : Position := ([0xcccccccc, 0xffff0000cccc, 0x5ff05ff04cc44cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040], 432070682106152140, 71777214291247308, 361700864173556804, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound65 : excluded 0xffffffffcccccccc target 5 nodeState65 :=
  joinSelected (ps := []) (codes := (readCodes 32 0x8230879260870877a00874974988268234980872c708779879782c82379779749c49879709c797ba7797797f977972e3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound64 : excluded 0xffffffffcccccccc target 6 nodeState64 :=
  joinSelected (ps := (group64_0States ++ ([nodeState65] ++ []))) (codes := (readCodes 25 0x8230879260870870c708769c69c82482369c49879749c00079729c29c0002dc69c0a369c0e3)) (by decide) (by decide) (by decide +kernel) (verified_append group64_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState65] from ⟨nodeBound65, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group54_2States : List Position := (readCodes 7 0xb65765754554a63663963).map (stepNumber 0xffffffffcccccccc nodeState54)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group54_2 : verifiedNodes 0xffffffffcccccccc target 6 group54_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [], .cut 27 [133, 1120], .cut 27 [], .cut 16 [100, 1088, 3139], .cut 64 [133, 1120, 3140], .cut 26 [133, 1120], .cut 1 [2, 166, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound54 : excluded 0xffffffffcccccccc target 7 nodeState54 :=
  joinSelected (ps := (group54_0States ++ ([nodeState55] ++ ([nodeState60] ++ ([nodeState62] ++ (group54_1States ++ ([nodeState64] ++ (group54_2States ++ [])))))))) (codes := (readCodes 99 0xc7864e3a82482369c69c823e3a82386469c69c8230008239270870879270009278230870874d869c49800000049800069c69c4d80004d84d80870870000000000000870874d80004974d88234d88669278668668238234d89274d84dc08708779728f2877970870874dc28f08f2dc0870870000004870000870872dc0002dc0a30870870000000000000870870a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group54_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState55] from ⟨nodeBound55, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState60] from ⟨nodeBound60, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState62] from ⟨nodeBound62, True.intro⟩) (verified_append group54_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState64] from ⟨nodeBound64, True.intro⟩) (verified_append group54_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def nodeState66 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group66_0States : List Position := (readCodes 1 0x160).map (stepNumber 0xffffffffcccccccc nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_0 : verifiedNodes 0xffffffffcccccccc target 6 group66_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 65 [2178]] (by decide +kernel)

def nodeState67 : Position := ([0x8c8c8c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 2358021260, 3435973836, 5787213826776645696, 2)

def nodeState68 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x333333338c8c8c8c, 0x5555555544444444], 3689348816240938124, 2358021260, 3689348813882916864, 1)

def group68_0States : List Position := (readCodes 2 0x30320).map (stepNumber 0xffffffffcccccccc nodeState68)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group68_0 : verifiedNodes 0xffffffffcccccccc target 4 group68_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 1120, 3140, 2056, 1184], .cut 6 [133, 3107, 2055, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound68 : excluded 0xffffffffcccccccc target 5 nodeState68 :=
  joinSelected (ps := (group68_0States ++ [])) (codes := (readCodes 57 0xd18d171c71c769cb8fb8fd18b8fd1790790769cd1869cd180870870a3d174d8d18797797f187974dcd17797b87b874dcb8f7974dc4dc797918918926d189179172dcd1778f78fb8f0000002dc2dc3dc0dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group68_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group67_0States : List Position := (readCodes 2 0x41331).map (stepNumber 0xffffffffcccccccc nodeState67)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group67_0 : verifiedNodes 0xffffffffcccccccc target 5 group67_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3074, 2054, 199, 1184], .cut 6 [3074, 2054, 199]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound67 : excluded 0xffffffffcccccccc target 6 nodeState67 :=
  joinSelected (ps := ([nodeState68] ++ (group67_0States ++ []))) (codes := (readCodes 78 0x824d17d1769c69cb8fb8f926b8fd1790790769c92669c926807807823d174d849c7977974dc79782bd17797b87b874dcb8f7974dc4dc79729c29c9262dc917917823d1778f78fb8f0000002dc2dc3dc0dc797b9779769c0a31c71c70001e8b8f0a3b8f0870870a31e44dc7974dc7972dc0a32dc4a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState68] from ⟨nodeBound68, True.intro⟩) (verified_append group67_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group66_1States : List Position := (readCodes 8 0x274074364264164064261161).map (stepNumber 0xffffffffcccccccc nodeState66)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group66_1 : verifiedNodes 0xffffffffcccccccc target 6 group66_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1120], .cut 6 [2052, 166, 1152], .cut 33 [], .cut 27 [], .cut 27 [], .cut 27 [133, 1120], .cut 33 [2, 3107], .cut 27 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound66 : excluded 0xffffffffcccccccc target 7 nodeState66 :=
  joinSelected (ps := (group66_0States ++ ([nodeState67] ++ (group66_1States ++ [])))) (codes := (readCodes 34 0x1c782469c82369c82392792782369c00069c0000000000000008239278239270874dc7977974dc2dc0000002dc0a30000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group66_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState67] from ⟨nodeBound67, True.intro⟩) (verified_append group66_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group2_13States : List Position := (readCodes 9 0x864f54b54e54a54d54954c54854).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_13 : verifiedNodes 0xffffffffcccccccc target 7 group2_13States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [65], .cut 24 [133, 1120], .cut 24 [133, 1120], .cut 24 [133, 1120], .cut 25 [133, 1120], .cut 25 [133, 1120], .cut 1 [2113], .cut 24 [133, 1120], .cut 33 [2]] (by decide +kernel)

def nodeState69 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x505050504044444, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 361700864173556804, 1085102592520670412, 6148914690950186052, 0)

def group69_0States : List Position := (readCodes 2 0x231131).map (stepNumber 0xffffffffcccccccc nodeState69)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group69_0 : verifiedNodes 0xffffffffcccccccc target 6 group69_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1120], .cut 2 [2052, 1125]] (by decide +kernel)

def nodeState70 : Position := ([0xcccccccc, 0xffff0000cccc, 0x5ff05ff04cc44cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 432070682106152140, 71777214291247308, 361700864173556804, 1)

def nodeState71 : Position := ([0xcccccccc, 0xffff0000cccc, 0x5ff05ff04cc44cc, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5050505040404040], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound71 : excluded 0xffffffffcccccccc target 5 nodeState71 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x8230879260870877a00874974988268234980872c70877980874870872dc087926087fa0)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound70 : excluded 0xffffffffcccccccc target 6 nodeState70 :=
  joinSelected (ps := ([nodeState71] ++ [])) (codes := (readCodes 45 0x8241c78231c71c77a01c77a08239278239270000870870c70879278230874971c73c71c779879786c8237977974dc4dc7970874dc0877970dc797ba7797797f977972e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState71] from ⟨nodeBound71, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group69_1States : List Position := (readCodes 6 0x375175353243043232).map (stepNumber 0xffffffffcccccccc nodeState69)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group69_1 : verifiedNodes 0xffffffffcccccccc target 6 group69_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1120], .cut 1 [2, 166, 1152], .cut 33 [133, 1120], .cut 27 [], .cut 27 [133, 1120, 2112], .cut 33 [2, 3107]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
