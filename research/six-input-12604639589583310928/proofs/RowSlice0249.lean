import RowSlice0248

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound78 : excluded 0xffffffffcccccccc target 7 nodeState78 :=
  joinSelected (ps := (group78_0States ++ ([nodeState79] ++ (group78_1States ++ ([nodeState80] ++ (group78_2States ++ [])))))) (codes := (readCodes 198 0x8641c71c782369c69c8231c71c786469c69c4d869c4980871c708708769c0874d81c70c7497823497087927087087823087497927497000e3ae3a0001c71c7000e3ae3a0001c71c70008238230009279270008238230009279270000008664dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a797000797a7a1c71c700069c69c0001c71c7a7a69c69c00082378fa7ac3378fa7a823823000c33c23000087087a7a497497a7a087087000497497000000000a7a000a7aa7a000a7a000000000a7aba7ba7000797797000ba7ba7a7a7977971e61c71c79079269079071c71c71e6926fa0000000b8f907823907907000907000823d170000004b3)) (by decide) (by decide) (by decide +kernel) (verified_append group78_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState79] from ⟨nodeBound79, True.intro⟩) (verified_append group78_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState80] from ⟨nodeBound80, True.intro⟩) (verified_append group78_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group74_1States : List Position := (readCodes 6 0xf40740e40d40540c40).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_1 : verifiedNodes 0xffffffffcccccccc target 7 group74_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088], .cut 1 [1061], .cut 16 [100], .cut 0 [1061], .cut 1 [], .cut 1 [133, 1088]] (by decide +kernel)

def nodeState81 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group81_0States : List Position := (readCodes 15 0x840b30a30930830b20720320a20920520120820b10710).map (stepNumber 0xffffffffcccccccc nodeState81)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group81_0 : verifiedNodes 0xffffffffcccccccc target 6 group81_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [133, 1088], .cut 1 [2053, 166, 1120], .cut 2 [4, 1093], .cut 34 [133, 1088], .cut 0 [5, 1094], .cut 34 [133, 1088], .cut 34 [133, 1088], .cut 2 [2052, 1093], .cut 62 [133, 1088], .cut 2 [2052, 1093], .cut 8 [133, 1088], .cut 10 [1061], .cut 69 [133, 1088], .cut 8 [133, 1088], .cut 26 [133, 1088]] (by decide +kernel)

def nodeState82 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x333333330000cccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group82_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState82)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group82_0 : verifiedNodes 0xffffffffcccccccc target 5 group82_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [68, 166, 1120], .cut 34 [3140, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound82 : excluded 0xffffffffcccccccc target 6 nodeState82 :=
  joinSelected (ps := (group82_0States ++ [])) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c0870870c74970870874974d849c7977974dc79782b823797ba7797797ba708708f08728792669c92669c78f78f823c23000a7aa7a000087497087497ba7797ba779769c92669cfa00a30a31e68239079074b31e60874b30878077971e67973e64b31e64a34a3)) (by decide) (by decide) (by decide +kernel) (verified_append group82_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group81_1States : List Position := (readCodes 16 0x761a61961561b60760b50750350a50950550150850b40a40).map (stepNumber 0xffffffffcccccccc nodeState81)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group81_1 : verifiedNodes 0xffffffffcccccccc target 6 group81_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [133, 1088], .cut 26 [133, 1088], .cut 2 [4, 1093], .cut 34 [133, 1088], .cut 0 [5, 1094], .cut 34 [133, 1088], .cut 34 [133, 1088], .cut 15 [], .cut 15 [5], .cut 15 [133, 1088], .cut 72 [133, 1088], .cut 1 [133, 1088, 3143], .cut 36 [3232, 166, 1120], .cut 36 [3232, 166, 1120], .cut 35 [133, 1088], .cut 72 [133, 1088]] (by decide +kernel)

def nodeState83 : Position := ([0x44444444, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group83_0States : List Position := (readCodes 1 0x130).map (stepNumber 0xffffffffcccccccc nodeState83)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group83_0 : verifiedNodes 0xffffffffcccccccc target 5 group83_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 166, 1120]] (by decide +kernel)

def nodeState84 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 72057589751908488, 1145324612, 72057589756382412, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound84 : excluded 0xffffffffcccccccc target 5 nodeState84 :=
  joinSelected (ps := []) (codes := (readCodes 60 0x1d878f78f1d84d80870874d809708708748792669c1c71c71d878f1d878f4d80874d808749c79779769c7877871d878f08708f0872877974dcba779769cf0ff0ffa078ff0f78f8230874e4087e0ff0f4e4907907f07f07797f0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound83 : excluded 0xffffffffcccccccc target 6 nodeState83 :=
  joinSelected (ps := (group83_0States ++ ([nodeState84] ++ []))) (codes := (readCodes 45 0x1d88238231d84d80870874d8097087087487926a3a926f2e78f78f1d8e2b087fab087bbb926ba7926b261d882b1d83d808708f0872877972fa4e44e4a7a000a7a000a7a)) (by decide) (by decide) (by decide +kernel) (verified_append group83_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState84] from ⟨nodeBound84, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group81_2States : List Position := (readCodes 7 0xa62962b52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState81)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group81_2 : verifiedNodes 0xffffffffcccccccc target 6 group81_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5, 166, 1120], .cut 6 [5, 166, 1120], .cut 6 [5, 166, 1120], .cut 48 [5, 166, 1120], .cut 48 [5, 166, 1120], .cut 73 [133, 1088], .cut 15 [5, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound81 : excluded 0xffffffffcccccccc target 7 nodeState81 :=
  joinSelected (ps := (group81_0States ++ ([nodeState82] ++ (group81_1States ++ ([nodeState83] ++ (group81_2States ++ [])))))) (codes := (readCodes 183 0x864926824823bb0823823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84978234970879270870878230874979274974dc9264dc797b2e7977979267974dcb2e4dc797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287a7a926926000d36936000926926a7ad36d2600082378fa7ac3378fa7a823823000c33c23000087087a7a497497a7a087087000497497a7aba7ba7000797797000ba7ba7a7a7977971e60001e6000926926000000fa00000001c70000000000008238230000000000008238230000870870004d84d80000870870004d84d80007977970004dc4dc0007977970004dc4dc000000000000a7aa7a000000000000a7aa7a000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group81_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState82] from ⟨nodeBound82, True.intro⟩) (verified_append group81_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState83] from ⟨nodeBound83, True.intro⟩) (verified_append group81_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group74_2States : List Position := (readCodes 4 0xc21f50e50d50).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_2 : verifiedNodes 0xffffffffcccccccc target 7 group74_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088], .cut 37 [1061], .cut 74 [1060], .cut 3 [133, 1088]] (by decide +kernel)

def nodeState85 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group85_0States : List Position := (readCodes 10 0xc31f21b21721f20720e20d20520c20).map (stepNumber 0xffffffffcccccccc nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_0 : verifiedNodes 0xffffffffcccccccc target 6 group85_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 75 [133, 1088], .cut 7 [3236, 1088], .cut 7 [2148, 3269, 1120], .cut 0 [1124, 1094], .cut 7 [3236, 1088], .cut 76 [1124, 1093], .cut 1 [2148, 166, 1120], .cut 3 [1124, 166, 1120], .cut 3 [1124, 166, 1120], .cut 50 [1124, 166, 1120]] (by decide +kernel)

def nodeState86 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x333333330000cccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group86_0States : List Position := (readCodes 19 0x643243943443b32732a51951b31631831431031b21621821421730530).map (stepNumber 0xffffffffcccccccc nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_0 : verifiedNodes 0xffffffffcccccccc target 5 group86_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 166, 1120], .cut 9 [2179, 166, 1120], .cut 43 [1091, 3269, 1120], .cut 6 [67, 1124, 199, 1152], .cut 43 [1091, 3269, 1120], .cut 6 [3139, 1124, 199, 1152], .cut 6 [133, 1088], .cut 6 [1124, 166, 1120], .cut 6 [1091, 166, 1120], .cut 3 [2116, 1157, 199, 1152], .cut 6 [3139, 1124, 199, 1152], .cut 45 [1091, 166, 1120], .cut 77 [133, 1088], .cut 1 [2115, 1157, 199, 1152], .cut 8 [1124, 166, 1120], .cut 78 [1124, 67], .cut 55 [1124, 166, 1120], .cut 51 [1124, 2115], .cut 78 [1124, 2115]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
