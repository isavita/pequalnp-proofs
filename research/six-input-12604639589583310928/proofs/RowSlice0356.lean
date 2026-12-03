import RowSlice0355

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound708 : excluded 0xffffffffcccccccc target 7 nodeState708 :=
  joinSelected (ps := (group708_0States ++ [])) (codes := (readCodes 34 0xb2e824823823863823a2ba2b8234d80870874d808728f28f0878230870879237971d878f78f1d81e60000001e6000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group708_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group690_7States : List Position := (readCodes 6 0xd64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_7 : verifiedNodes 0xffffffffcccccccc target 7 group690_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [1], .cut 28 [1061], .cut 29 [1], .cut 29 [1], .cut 26 [5, 1094], .cut 27 [2053, 1094]] (by decide +kernel)

def nodeState709 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group709_0States : List Position := (readCodes 3 0x241141140).map (stepNumber 0xffffffffcccccccc nodeState709)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group709_0 : verifiedNodes 0xffffffffcccccccc target 6 group709_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1029, 1094], .cut 36 [3232, 1094], .cut 12 [5, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound709 : excluded 0xffffffffcccccccc target 7 nodeState709 :=
  joinSelected (ps := (group709_0States ++ [])) (codes := (readCodes 24 0x864823823864826e3a8648238648234d87974dc4dc79778f2dc2dc78f1e60000001e6000)) (by decide) (by decide) (by decide +kernel) (verified_append group709_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState710 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group710_0States : List Position := (readCodes 6 0x261161360260160060).map (stepNumber 0xffffffffcccccccc nodeState710)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group710_0 : verifiedNodes 0xffffffffcccccccc target 6 group710_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5, 1094], .cut 26 [1061], .cut 26 [1061], .cut 36 [1061, 1126], .cut 72 [1061], .cut 62 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound710 : excluded 0xffffffffcccccccc target 7 nodeState710 :=
  joinSelected (ps := (group710_0States ++ [])) (codes := (readCodes 26 0x9268248238238638239279278230874dc7977974dc1d878f78f1d81e60000001e6000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group710_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group690_8States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_8 : verifiedNodes 0xffffffffcccccccc target 7 group690_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [5, 1094], .cut 36 [3232, 1094], .cut 29 [1], .cut 72 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound690 : excluded 0xffffffffcccccccc target 8 nodeState690 :=
  joinSelected (ps := (group690_0States ++ ([nodeState691] ++ (group690_1States ++ ([nodeState695] ++ (group690_2States ++ ([nodeState700] ++ (group690_3States ++ ([nodeState703] ++ (group690_4States ++ ([nodeState705] ++ (group690_5States ++ ([nodeState707] ++ (group690_6States ++ ([nodeState708] ++ (group690_7States ++ ([nodeState709] ++ ([nodeState710] ++ (group690_8States ++ []))))))))))))))))))) (codes := (readCodes 232 0x864926824000823bb0823000823926823000864bb08630004d8e3a4d8000087926087000087e3a0870004d89264d8000bab823823000087927087000087823087000bab9279230004dc9264dc000797b2e7970007979267970004dcb2e4dc000ba7823823000797a2b797000797823797000ba7a2ba230007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d800000082382300078fc3378f00078f82378f000000c33c2300078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0001e60001e6000000926926000000000d180000000001c70000000000000000000870870000004d84d80000000870870000004d84d80000007977970000004dc4dc0000007977970000004dc4dc00000078f78f0000001d81d800000078f78f0000001d81d8000000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group690_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState691] from ⟨nodeBound691, True.intro⟩) (verified_append group690_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState695] from ⟨nodeBound695, True.intro⟩) (verified_append group690_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState700] from ⟨nodeBound700, True.intro⟩) (verified_append group690_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState703] from ⟨nodeBound703, True.intro⟩) (verified_append group690_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState705] from ⟨nodeBound705, True.intro⟩) (verified_append group690_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState707] from ⟨nodeBound707, True.intro⟩) (verified_append group690_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState708] from ⟨nodeBound708, True.intro⟩) (verified_append group690_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState709] from ⟨nodeBound709, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState710] from ⟨nodeBound710, True.intro⟩) (verified_append group690_8 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))

def group689_1States : List Position := (readCodes 1 0xd50).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_1 : verifiedNodes 0xffffffffcccccccc target 8 group689_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1061]] (by decide +kernel)

def nodeState711 : Position := ([0x88888888, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 2290649224, 3435973836, 6148914690950186052, 2)

def group711_0States : List Position := (readCodes 13 0xc30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState711)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group711_0 : verifiedNodes 0xffffffffcccccccc target 7 group711_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [1061], .cut 1 [5, 1094], .cut 35 [1061], .cut 15 [1061], .cut 15 [2053, 1094], .cut 0 [1061], .cut 35 [1061], .cut 0 [1061], .cut 0 [2053, 1094], .cut 15 [1061], .cut 35 [1061], .cut 8 [1061], .cut 8 [2053, 1094]] (by decide +kernel)

def nodeState712 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff88cc88cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 71777216572983500, 2290649224, 71777214291247308, 1)

def group712_0States : List Position := (readCodes 25 0x962b52852b42842b32732b51851731631531431721521b50750a40940730630530430620420).map (stepNumber 0xffffffffcccccccc nodeState712)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group712_0 : verifiedNodes 0xffffffffcccccccc target 6 group712_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1152, 1127], .cut 9 [3, 1094], .cut 8 [2053, 1094], .cut 1 [1125, 1094], .cut 8 [5, 1094], .cut 1 [3173, 1094], .cut 155 [1120, 1094], .cut 133 [1061], .cut 1 [2053, 1152], .cut 1 [2053, 1152, 1127], .cut 69 [1061], .cut 3 [2053, 1152, 1127], .cut 36 [128, 1094], .cut 0 [1124, 1094], .cut 36 [3200, 1094], .cut 0 [3172, 1094], .cut 29 [2049, 1152], .cut 186 [1061], .cut 8 [2053, 1094], .cut 35 [1061], .cut 50 [2053, 1152, 1127], .cut 68 [3, 1094], .cut 81 [2053, 1152, 1127], .cut 9 [3, 1094], .cut 106 [1061]] (by decide +kernel)

def group712_1States : List Position := (readCodes 13 0xb63a63963863b53a53953853b43a43943843a62).map (stepNumber 0xffffffffcccccccc nodeState712)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group712_1 : verifiedNodes 0xffffffffcccccccc target 6 group712_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053, 1152, 1127], .cut 12 [67, 1094], .cut 27 [1091, 1094], .cut 27 [2115, 1094], .cut 12 [3139, 1094], .cut 81 [2053, 1094], .cut 1 [1061, 1158], .cut 40 [3173, 1094], .cut 92 [5, 1094], .cut 1 [3, 1094], .cut 56 [1061, 1062], .cut 56 [2053, 1094], .cut 1 [1061, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound712 : excluded 0xffffffffcccccccc target 7 nodeState712 :=
  joinSelected (ps := (group712_0States ++ (group712_1States ++ []))) (codes := (readCodes 234 0x8641c71c7823bb08238231c71c7864bb08634d8e3a4980871c7087087e3a0874d81c70c7bab823823087927087087823087bab9279230001c71c7000b2eb2e0001c71c7000b2e3cf000823823000a2ba2b000823823000a2ba2b00008708700028f28f00008708700028f28f4dc1c71c7000b2e3c70001c71c74dcb2e4dc0008238234dca2b4dc4dc8234dc000a2ba2b0000870874dc28f28f4dc08708700028f28f0000007971d81c71c778fd3678f78f1c71c71d8d361d700082382378fc3378f78f82378f000c33c2378f0870872dc4970972dc08708778f49748778f00078f1d80001d81d80001d878f00078f78f00078f1d84dc1d81d80001d878f4dc78f1e61c71c79079269079071c71c71e6926d18000000b8f9070870870008660e6000087087907866807b0f000b0f907000907907000907b0f000b0fb0f4dcb0f9070009079074dc907b0f000b0fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group712_0 (verified_append group712_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
