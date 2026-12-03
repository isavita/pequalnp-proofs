import RowSlice0368

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group0_2States : List Position := (readCodes 2 0xd40940).map (stepNumber 0xffffffffcccccccc nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_2 : verifiedNodes 0xffffffffcccccccc target 9 group0_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [], .cut 16 []] (by decide +kernel)

def nodeState776 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group776_0States : List Position := (readCodes 13 0xc30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_0 : verifiedNodes 0xffffffffcccccccc target 8 group776_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [], .cut 1 [2053], .cut 35 [], .cut 33 [], .cut 33 [5], .cut 34 [], .cut 62 [], .cut 34 [], .cut 34 [5], .cut 33 [], .cut 62 [], .cut 8 [], .cut 8 [5]] (by decide +kernel)

def nodeState777 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 71777215432115404, 1145324612, 71777214291247308, 1)

def group777_0States : List Position := (readCodes 22 0xf40e40d40c40f30730e30630d30530c30430f20e20620d20c20420f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_0 : verifiedNodes 0xffffffffcccccccc target 7 group777_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 10 [], .cut 7 [5, 1152], .cut 0 [5, 1152], .cut 2 [5, 1152], .cut 8 [5, 1152], .cut 8 [5, 1152], .cut 163 [5], .cut 9 [2051], .cut 9 [2051], .cut 11 [5, 1152], .cut 8 [5], .cut 163 [5], .cut 1 [1125], .cut 163 [5], .cut 8 [2053], .cut 9 [2051], .cut 1 [3173], .cut 11 [5, 1152], .cut 12 [5, 1152], .cut 28 [1120], .cut 133 [], .cut 134 [2051]] (by decide +kernel)

def nodeState778 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group778_0States : List Position := (readCodes 12 0xb32732b51851731631531431721521b50750).map (stepNumber 0xffffffffcccccccc nodeState778)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group778_0 : verifiedNodes 0xffffffffcccccccc target 6 group778_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1152], .cut 1 [5, 1152, 1127], .cut 69 [1061], .cut 3 [5, 1152, 1127], .cut 4 [1061], .cut 34 [1124, 1094], .cut 4 [1061], .cut 34 [3172, 1094], .cut 29 [1, 1152], .cut 29 [1, 1152], .cut 8 [5, 1094], .cut 69 [1061]] (by decide +kernel)

def nodeState779 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group779_0States : List Position := (readCodes 1 0x42).map (stepNumber 0xffffffffcccccccc nodeState779)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group779_0 : verifiedNodes 0xffffffffcccccccc target 5 group779_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061]] (by decide +kernel)

def nodeState780 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound780 : excluded 0xffffffffcccccccc target 5 nodeState780 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c77971c71cf08708f0877977974dc797a237877871d878f79790790790f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound779 : excluded 0xffffffffcccccccc target 6 nodeState779 :=
  joinSelected (ps := (group779_0States ++ ([nodeState780] ++ []))) (codes := (readCodes 45 0x1c78231c78631c77971c71cf8237977970004980870870c782308708792308f1c73cf1c74dc8234dc4dca237974dc7970000874dc087a667877871d878f79790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group779_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState780] from ⟨nodeBound780, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group778_1States : List Position := (readCodes 4 0x862b52852a42).map (stepNumber 0xffffffffcccccccc nodeState778)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group778_1 : verifiedNodes 0xffffffffcccccccc target 6 group778_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1152, 1127], .cut 81 [5, 1152, 1127], .cut 9 [2051, 1094], .cut 41 [5, 1152, 1127]] (by decide +kernel)

def nodeState781 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group781_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState781)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group781_0 : verifiedNodes 0xffffffffcccccccc target 5 group781_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound781 : excluded 0xffffffffcccccccc target 6 nodeState781 :=
  joinSelected (ps := (group781_0States ++ [])) (codes := (readCodes 45 0x1cf1c78231c7863797a2b7978234980870870c708728708f0878230870879231c73c71c74dc7970007974dc8234dc4dca640874dc087a661d878f78778790790f797907)) (by decide) (by decide) (by decide +kernel) (verified_append group781_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group778_2States : List Position := (readCodes 12 0xb63a63963863b53a53953853b43a43943843).map (stepNumber 0xffffffffcccccccc nodeState778)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group778_2 : verifiedNodes 0xffffffffcccccccc target 6 group778_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [67, 1094], .cut 55 [1061], .cut 55 [1061], .cut 26 [3139, 1094], .cut 81 [5, 1094], .cut 1 [1061, 1158], .cut 40 [3173, 1094], .cut 93 [2053, 1094], .cut 41 [5, 1094], .cut 1 [1061, 1060], .cut 1 [2051, 1094], .cut 41 [1061, 3110]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound778 : excluded 0xffffffffcccccccc target 7 nodeState778 :=
  joinSelected (ps := (group778_0States ++ ([nodeState779] ++ (group778_1States ++ ([nodeState781] ++ (group778_2States ++ [])))))) (codes := (readCodes 186 0x8641c71c7823bb08238231c71c7864bb08634d8e3a4980871c7087087e3a0874d81c70c7bab823823087927087087823087bab9279230001c71c7000b2e3cf0001c71c7000b2eb2e000823823000a2ba2b000823823000a2ba2b000087087000babbab000087087000babbab0001c71c7797b2e7977971c71c7000b2e1cf000823823797a2b797797823797000a2ba2b79708708700028f08f00008708779728f2870000004dc1d81c71c778fd3678f78f1c71c71d8d361d700082382378fc3378f78f82378f000c33c2378f0870872dc4970972dc08708778f4974872dc0002dc78f00078f78f00078f2dc0002dc78f0007871d87977871d80001d878f79778f1e61c71c79079269079071c71c71e6926d180000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group778_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState779] from ⟨nodeBound779, True.intro⟩) (verified_append group778_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState781] from ⟨nodeBound781, True.intro⟩) (verified_append group778_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group777_1States : List Position := (readCodes 25 0xc51f41e41d41c41f31731e31631d31531c31431f21721e21d21521c21f60e60d60c60d50950).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_1 : verifiedNodes 0xffffffffcccccccc target 7 group777_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1120], .cut 16 [4, 1120], .cut 1 [5, 1152], .cut 36 [3232, 1152], .cut 35 [1125], .cut 72 [1120], .cut 3 [5, 1152], .cut 69 [], .cut 80 [4], .cut 3 [5, 1152], .cut 3 [5, 1152], .cut 3 [5, 1152], .cut 4 [], .cut 69 [], .cut 34 [1124], .cut 69 [], .cut 4 [], .cut 4 [5, 1152], .cut 34 [3172], .cut 197 [], .cut 6 [5, 1152], .cut 13 [5, 1152], .cut 6 [5, 1152], .cut 6 [5, 1152], .cut 48 [5, 1152]] (by decide +kernel)

def group777_2States : List Position := (readCodes 11 0xc42f32b32732f61e61d61c61f51e51d51).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_2 : verifiedNodes 0xffffffffcccccccc target 7 group777_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [5, 1152], .cut 19 [5, 1152], .cut 48 [5, 1152], .cut 33 [5, 1152], .cut 97 [1125], .cut 15 [5, 1152], .cut 34 [5, 1152], .cut 8 [5], .cut 69 [], .cut 80 [4], .cut 50 [5, 1152]] (by decide +kernel)

def nodeState782 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group782_0States : List Position := (readCodes 19 0x954454b43743a62962b42642842442042b32632832432741541640440).map (stepNumber 0xffffffffcccccccc nodeState782)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group782_0 : verifiedNodes 0xffffffffcccccccc target 6 group782_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 51 [5, 1152], .cut 9 [2115, 2084], .cut 13 [5, 1152], .cut 13 [5, 1152], .cut 68 [2051], .cut 26 [67, 1124], .cut 55 [5, 1152], .cut 26 [3139, 1124], .cut 26 [], .cut 26 [5, 1152], .cut 26 [1091], .cut 69 [], .cut 26 [3139, 1124], .cut 1 [1091, 1060], .cut 1 [2051, 1124], .cut 1 [2115, 38, 1184], .cut 8 [5, 1152], .cut 1 [5, 1152, 1157], .cut 1 [5, 1152, 1157]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
