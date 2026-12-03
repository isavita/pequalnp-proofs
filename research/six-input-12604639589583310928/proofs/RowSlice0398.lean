import RowSlice0397

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound948 : excluded 0xffffffffcccccccc target 8 nodeState948 :=
  joinSelected (ps := (group948_0States ++ [])) (codes := (readCodes 69 0x926864e3a824823000823823e3a8238640008638230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group948_0 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))

def group908_7States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_7 : verifiedNodes 0xffffffffcccccccc target 8 group908_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2053], .cut 66 [2053], .cut 64 [2053], .cut 64 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound908 : excluded 0xffffffffcccccccc target 9 nodeState908 :=
  joinSelected (ps := (group908_0States ++ ([nodeState909] ++ (group908_1States ++ ([nodeState913] ++ (group908_2States ++ ([nodeState938] ++ (group908_3States ++ ([nodeState941] ++ (group908_4States ++ ([nodeState944] ++ (group908_5States ++ ([nodeState946] ++ (group908_6States ++ ([nodeState948] ++ (group908_7States ++ [])))))))))))))))) (codes := (readCodes 224 0x864926824000823bb0823000823926823000864bb08630004d8e3a4d8000087926087000087e3a0870004d89264d80000878230870008669278660008668238230000879270870004dc9264dc000797b2e7970007979267970004dcb2e4dc000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870001d89261d800078fd3678f00078f92678f0001d8d361d800078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f0000000000a40000000001c70000000000000000004d84d80000000870870000004d84d80000000870870000004dc4dc0000007977970000004dc4dc0000007977970000001d81d800000078f78f0000001d81d800000078f78f0000000000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group908_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState909] from ⟨nodeBound909, True.intro⟩) (verified_append group908_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState913] from ⟨nodeBound913, True.intro⟩) (verified_append group908_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState938] from ⟨nodeBound938, True.intro⟩) (verified_append group908_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState941] from ⟨nodeBound941, True.intro⟩) (verified_append group908_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState944] from ⟨nodeBound944, True.intro⟩) (verified_append group908_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState946] from ⟨nodeBound946, True.intro⟩) (verified_append group908_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState948] from ⟨nodeBound948, True.intro⟩) (verified_append group908_7 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro))))))))))))))))

def nodeState949 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444], 6148914689804861440, 3435973836, 6148914690950186052, 3)

def group949_0States : List Position := (readCodes 4 0xc21d50950550).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_0 : verifiedNodes 0xffffffffcccccccc target 8 group949_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1029], .cut 36 [], .cut 36 [], .cut 3 [3077]] (by decide +kernel)

def nodeState950 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group950_0States : List Position := (readCodes 25 0x971761a61661261961561161461a51951a41941b31731b21621b30730330630530830430030).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_0 : verifiedNodes 0xffffffffcccccccc target 7 group950_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3077], .cut 0 [3077], .cut 43 [3077], .cut 7 [3077], .cut 0 [3077], .cut 7 [3077], .cut 7 [3077], .cut 137 [2179], .cut 3 [1124, 3110], .cut 3 [1124, 3110], .cut 1 [3172, 3110], .cut 3 [1124, 3110], .cut 13 [1124, 3110], .cut 6 [1124, 3110], .cut 48 [1124, 3110], .cut 19 [1124, 3110], .cut 2 [1124], .cut 7 [2148], .cut 7 [2148], .cut 72 [1124], .cut 2 [1124], .cut 2 [1124], .cut 72 [1124], .cut 7 [2148], .cut 45 [1029]] (by decide +kernel)

def group950_1States : List Position := (readCodes 3 0xb32732a71).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_1 : verifiedNodes 0xffffffffcccccccc target 7 group950_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1124, 3110], .cut 1 [2148, 3110], .cut 3 [1124, 3110]] (by decide +kernel)

def nodeState951 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group951_0States : List Position := (readCodes 2 0x162042).map (stepNumber 0xffffffffcccccccc nodeState951)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group951_0 : verifiedNodes 0xffffffffcccccccc target 6 group951_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3077], .cut 7 [1091, 2181]] (by decide +kernel)

def nodeState952 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 48038393175395532, 72057589756382412, 6148914689804861440, 2)

def nodeState953 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound953 : excluded 0xffffffffcccccccc target 5 nodeState953 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c73c71c71cf08708f0878667977974dc8238231d81d83d81e68230e4823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound952 : excluded 0xffffffffcccccccc target 6 nodeState952 :=
  joinSelected (ps := ([nodeState953] ++ [])) (codes := (readCodes 45 0x8641c78231c71c73c71c71cf823000823b274980870870c708786682308708f1c749c1c74dc4dc8238644dc7977974dcba70874dc08769778f78f1d84dcb8fb8f4dc6b3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState953] from ⟨nodeBound953, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState954 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def nodeState955 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound955 : excluded 0xffffffffcccccccc target 5 nodeState955 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x874980870c708708f0878661c73c71c71cf7977974dcc7a8231d81d83d81e60a30a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group954_0States : List Position := (readCodes 1 0x63).map (stepNumber 0xffffffffcccccccc nodeState954)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group954_0 : verifiedNodes 0xffffffffcccccccc target 5 group954_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound954 : excluded 0xffffffffcccccccc target 6 nodeState954 :=
  joinSelected (ps := ([nodeState955] ++ (group954_0States ++ []))) (codes := (readCodes 36 0x874980870c78660878230878241c78231c708708f0870001c73c71c71cf823000823b230874dc0876970870970874870870a3087b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState955] from ⟨nodeBound955, True.intro⟩) (verified_append group954_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group951_1States : List Position := (readCodes 1 0x263).map (stepNumber 0xffffffffcccccccc nodeState951)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group951_1 : verifiedNodes 0xffffffffcccccccc target 6 group951_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1124, 1124]] (by decide +kernel)

def nodeState956 : Position := ([0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555500000000, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound956 : excluded 0xffffffffcccccccc target 6 nodeState956 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x9261c73c71c71cf86482382386408708f0878667977974dcc7a8231d81d83d81e68230e4823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
