import RowSlice0398

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group951_2States : List Position := (readCodes 2 0x364064).map (stepNumber 0xffffffffcccccccc nodeState951)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group951_2 : verifiedNodes 0xffffffffcccccccc target 6 group951_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 3110], .cut 9 [2179]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound951 : excluded 0xffffffffcccccccc target 7 nodeState951 :=
  joinSelected (ps := (group951_0States ++ ([nodeState952] ++ ([nodeState954] ++ (group951_1States ++ ([nodeState956] ++ (group951_2States ++ []))))))) (codes := (readCodes 62 0x9268641c78231c78648238238641c73c71c71cf000ba7ba7000823000823b274980870870c708700000008708786682308708f1c749c1c74dc4dc0000004dc4dcc7a8234dc7977974dc0000874dc087697ba71d81d83d81f00e40e4ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group951_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState952] from ⟨nodeBound952, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState954] from ⟨nodeBound954, True.intro⟩) (verified_append group951_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState956] from ⟨nodeBound956, True.intro⟩) (verified_append group951_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))

def group950_2States : List Position := (readCodes 25 0x163863463063b53a53953853b43a43943843b72872b62762362662562862462062a52952a42).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_2 : verifiedNodes 0xffffffffcccccccc target 7 group950_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 3110], .cut 1 [1124, 3110], .cut 40 [1124, 3110], .cut 41 [1124], .cut 41 [1124], .cut 41 [1124, 3110], .cut 9 [2179], .cut 41 [1124], .cut 9 [2179], .cut 9 [2179], .cut 9 [2179, 3110], .cut 41 [1124, 3110], .cut 154 [1124], .cut 6 [67, 3110], .cut 13 [3077], .cut 13 [3077], .cut 6 [3139, 3110], .cut 1 [3077], .cut 1 [1124, 3110], .cut 16 [1091, 3109], .cut 1 [3077], .cut 7 [3077], .cut 72 [1124], .cut 7 [3077], .cut 7 [2148]] (by decide +kernel)

def group950_3States : List Position := (readCodes 2 0x963563).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_3 : verifiedNodes 0xffffffffcccccccc target 7 group950_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148], .cut 72 [1124]] (by decide +kernel)

def nodeState957 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00cccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393175395532, 72057589756382412, 6148914689804861440, 2)

def group957_0States : List Position := (readCodes 25 0xa52952852b42a42942842b32732a32932532132832b21721621521821421021720620520420).map (stepNumber 0xffffffffcccccccc nodeState957)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group957_0 : verifiedNodes 0xffffffffcccccccc target 6 group957_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133], .cut 36 [], .cut 8 [2181], .cut 36 [], .cut 75 [3077, 2053], .cut 75 [3077, 2053], .cut 75 [3077, 2053], .cut 41 [1124], .cut 36 [3205], .cut 41 [3172], .cut 56 [1124, 3110, 2049], .cut 8 [2051], .cut 9 [2179], .cut 4 [3077, 2052], .cut 9 [2179], .cut 36 [133], .cut 41 [1124, 3110, 2049], .cut 8 [3], .cut 53 [67], .cut 39 [1092], .cut 39 [2116], .cut 53 [3139], .cut 1 [2049], .cut 16 [1091, 3109, 2049], .cut 66 [1124, 3110, 2049]] (by decide +kernel)

def group957_1States : List Position := (readCodes 5 0xb62a62962862b52).map (stepNumber 0xffffffffcccccccc nodeState957)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group957_1 : verifiedNodes 0xffffffffcccccccc target 6 group957_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1], .cut 34 [5], .cut 56 [1028], .cut 56 [2052], .cut 34 [3077]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound957 : excluded 0xffffffffcccccccc target 7 nodeState957 :=
  joinSelected (ps := (group957_0States ++ (group957_1States ++ []))) (codes := (readCodes 108 0x864e3a8648231c71c7823e3a8238641c71c74d869c4980871c708708769c0874d81c70c70878230878669278668668238230879270870001c71c700069c69c0001c71c700069c69c000864864000823823000864864000823823000087087000babbab000087087000babbab000000797000ba7797000000000000ba7ba700000078f1d800078f1d80001d80000000006bb000b8f0e4000b8f0e40000e46bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group957_0 (verified_append group957_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group950_4States : List Position := (readCodes 7 0x973873b63763363a63663).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_4 : verifiedNodes 0xffffffffcccccccc target 7 group950_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [3077], .cut 72 [1124], .cut 7 [], .cut 7 [2148], .cut 7 [3077], .cut 34 [3077], .cut 45 [1029]] (by decide +kernel)

def nodeState958 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555500000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group958_0States : List Position := (readCodes 4 0x162132320020).map (stepNumber 0xffffffffcccccccc nodeState958)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group958_0 : verifiedNodes 0xffffffffcccccccc target 6 group958_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1124, 32], .cut 36 [], .cut 15 [3077], .cut 45 [2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound958 : excluded 0xffffffffcccccccc target 7 nodeState958 :=
  joinSelected (ps := (group958_0States ++ [])) (codes := (readCodes 43 0xe3a86469c82369c8648238238644d80870874d8087babbab0870878668230871c70008648238648234d80874d80874dc79700079778f1d81d878f0000e40e4000)) (by decide) (by decide) (by decide +kernel) (verified_append group958_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group950_5States : List Position := (readCodes 2 0x464b73).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_5 : verifiedNodes 0xffffffffcccccccc target 7 group950_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3077], .cut 26 [1124]] (by decide +kernel)

def nodeState959 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group959_0States : List Position := (readCodes 9 0x75373273173073372072271171).map (stepNumber 0xffffffffcccccccc nodeState959)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group959_0 : verifiedNodes 0xffffffffcccccccc target 6 group959_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [2148, 2149], .cut 2 [2116, 1157], .cut 8 [1124], .cut 9 [2179, 100], .cut 216 [67], .cut 13 [], .cut 13 [3077, 2051], .cut 13 [1124], .cut 64 [1124, 67]] (by decide +kernel)

def nodeState960 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound960 : excluded 0xffffffffcccccccc target 6 nodeState960 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x69c1c769c1c7087087823866823e3b823e3b823a2382382b1d8c238231d89070a3b8f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound959 : excluded 0xffffffffcccccccc target 7 nodeState959 :=
  joinSelected (ps := (group959_0States ++ ([nodeState960] ++ []))) (codes := (readCodes 33 0x1c769c69c1c70008238230008241c78231c708769c1c769c1c7000000000000000ba7ba70001d80000001d81e80a3b8fb8f)) (by decide) (by decide) (by decide +kernel) (verified_append group959_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState960] from ⟨nodeBound960, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group950_6States : List Position := (readCodes 10 0xb76776775575765665565465764664).map (stepNumber 0xffffffffcccccccc nodeState950)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group950_6 : verifiedNodes 0xffffffffcccccccc target 7 group950_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1124], .cut 72 [1124], .cut 1 [1124, 34], .cut 66 [1124, 3110], .cut 1 [1124, 2082], .cut 64 [1124, 3110], .cut 66 [1124, 3110], .cut 64 [1124, 3110], .cut 72 [1124], .cut 1 [5, 1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound950 : excluded 0xffffffffcccccccc target 8 nodeState950 :=
  joinSelected (ps := (group950_0States ++ (group950_1States ++ ([nodeState951] ++ (group950_2States ++ (group950_3States ++ ([nodeState957] ++ (group950_4States ++ ([nodeState958] ++ (group950_5States ++ ([nodeState959] ++ (group950_6States ++ [])))))))))))) (codes := (readCodes 231 0x9268640008648231c71c78230008238641c71c78640008648230008238230008238640008644d869c4980871c708708769c0874d81c70c7087000087bab000babbab000bab0870000870878230878669278668668238230879270870001c71c700069c69c0001c71c700069c69c000000000000000000000000000000000000000823823000e3be3b000823823000e3be3b000087087000fbbfbb000087087000fbbfbb0001c71c7ba73cf3c7ba71c71c70003cf1cf000000000ba7000ba7ba7000ba7000000000ba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f2870000007971d81c71c700069c69c0001c71c71d869c1d71d80001d80000000000000000001d80001d81d88231d8000c338330008238231d8c331d81d80870870004970970000870871d849748700000078f000ba7ba71d80001d80000000000e40000e40e40000e4000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group950_0 (verified_append group950_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState951] from ⟨nodeBound951, True.intro⟩) (verified_append group950_2 (verified_append group950_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState957] from ⟨nodeBound957, True.intro⟩) (verified_append group950_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState958] from ⟨nodeBound958, True.intro⟩) (verified_append group950_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState959] from ⟨nodeBound959, True.intro⟩) (verified_append group950_6 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
