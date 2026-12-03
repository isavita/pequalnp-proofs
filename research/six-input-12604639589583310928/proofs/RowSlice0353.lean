import RowSlice0352

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState689 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group689_0States : List Position := (readCodes 3 0xf40b40740).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_0 : verifiedNodes 0xffffffffcccccccc target 8 group689_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [1061], .cut 1 [1061]] (by decide +kernel)

def nodeState690 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group690_0States : List Position := (readCodes 13 0xc30830f20b20e20a20d20920c20820f10b10710).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_0 : verifiedNodes 0xffffffffcccccccc target 7 group690_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [1061], .cut 1 [2053, 1094], .cut 35 [1061], .cut 33 [1061], .cut 33 [5, 1094], .cut 34 [1061], .cut 62 [1061], .cut 34 [1061], .cut 34 [5, 1094], .cut 33 [1061], .cut 62 [1061], .cut 8 [1061], .cut 8 [5, 1094]] (by decide +kernel)

def nodeState691 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 71777215432115404, 1145324612, 71777214291247308, 1)

def group691_0States : List Position := (readCodes 20 0xb32732b51851731631531431721521b50750a40940730630530430620420).map (stepNumber 0xffffffffcccccccc nodeState691)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group691_0 : verifiedNodes 0xffffffffcccccccc target 6 group691_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1152, 1127], .cut 9 [2051, 1094], .cut 8 [5, 1094], .cut 1 [1125, 1094], .cut 8 [2053, 1094], .cut 1 [3173, 1094], .cut 28 [1120, 1094], .cut 133 [1061], .cut 1 [5, 1152], .cut 1 [5, 1152, 1127], .cut 69 [1061], .cut 3 [5, 1152, 1127], .cut 4 [1061], .cut 34 [1124, 1094], .cut 4 [1061], .cut 34 [3172, 1094], .cut 29 [1, 1152], .cut 29 [1, 1152], .cut 8 [5, 1094], .cut 69 [1061]] (by decide +kernel)

def nodeState692 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group692_0States : List Position := (readCodes 1 0x42).map (stepNumber 0xffffffffcccccccc nodeState692)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group692_0 : verifiedNodes 0xffffffffcccccccc target 5 group692_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061]] (by decide +kernel)

def nodeState693 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound693 : excluded 0xffffffffcccccccc target 5 nodeState693 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c77971c71cf08708f0877977974dc797a237877871d878f79790790790f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound692 : excluded 0xffffffffcccccccc target 6 nodeState692 :=
  joinSelected (ps := (group692_0States ++ ([nodeState693] ++ []))) (codes := (readCodes 45 0x1c78231c78631c77971c71cf8237977970004980870870c782308708792308f1c73cf1c74dc8234dc4dca237974dc7970000874dc087a667877871d878f79790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group692_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState693] from ⟨nodeBound693, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group691_1States : List Position := (readCodes 4 0x862b52852a42).map (stepNumber 0xffffffffcccccccc nodeState691)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group691_1 : verifiedNodes 0xffffffffcccccccc target 6 group691_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1152, 1127], .cut 81 [5, 1152, 1127], .cut 9 [2051, 1094], .cut 41 [5, 1152, 1127]] (by decide +kernel)

def nodeState694 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group694_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState694)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group694_0 : verifiedNodes 0xffffffffcccccccc target 5 group694_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound694 : excluded 0xffffffffcccccccc target 6 nodeState694 :=
  joinSelected (ps := (group694_0States ++ [])) (codes := (readCodes 45 0x1cf1c78231c7863797a2b7978234980870870c708728708f0878230870879231c73c71c74dc7970007974dc8234dc4dca640874dc087a661d878f78778790790f797907)) (by decide) (by decide) (by decide +kernel) (verified_append group694_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group691_2States : List Position := (readCodes 12 0xb63a63963863b53a53953853b43a43943843).map (stepNumber 0xffffffffcccccccc nodeState691)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group691_2 : verifiedNodes 0xffffffffcccccccc target 6 group691_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [67, 1094], .cut 55 [1061], .cut 55 [1061], .cut 26 [3139, 1094], .cut 81 [5, 1094], .cut 1 [1061, 1158], .cut 40 [3173, 1094], .cut 93 [2053, 1094], .cut 41 [5, 1094], .cut 1 [1061, 1060], .cut 1 [2051, 1094], .cut 41 [1061, 3110]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound691 : excluded 0xffffffffcccccccc target 7 nodeState691 :=
  joinSelected (ps := (group691_0States ++ ([nodeState692] ++ (group691_1States ++ ([nodeState694] ++ (group691_2States ++ [])))))) (codes := (readCodes 234 0x8641c71c7823bb08238231c71c7864bb08634d8e3a4980871c7087087e3a0874d81c70c7bab823823087927087087823087bab9279230001c71c7000b2e3cf0001c71c7000b2eb2e000823823000a2ba2b000823823000a2ba2b000087087000babbab000087087000babbab0001c71c7797b2e7977971c71c7000b2e1cf000823823797a2b797797823797000a2ba2b79708708700028f08f00008708779728f2870000004dc1d81c71c778fd3678f78f1c71c71d8d361d700082382378fc3378f78f82378f000c33c2378f0870872dc4970972dc08708778f4974872dc0002dc78f00078f78f00078f2dc0002dc78f0007871d87977871d80001d878f79778f1e61c71c79079269079071c71c71e6926d180000000a39070870870008660e60000870879078668073ee000b0f9070009079070009073ee0003ee3ee7977979070009079077979073ee00090fd1778fd07907a7a90790778f907d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append group691_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState692] from ⟨nodeBound692, True.intro⟩) (verified_append group691_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState694] from ⟨nodeBound694, True.intro⟩) (verified_append group691_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group690_1States : List Position := (readCodes 7 0xc40840f30b30e30a30d30).map (stepNumber 0xffffffffcccccccc nodeState690)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group690_1 : verifiedNodes 0xffffffffcccccccc target 7 group690_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [1061], .cut 69 [1061], .cut 62 [1061], .cut 8 [1061], .cut 163 [5, 1094], .cut 26 [1061], .cut 26 [5, 1094]] (by decide +kernel)

def nodeState695 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def nodeState696 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group696_0States : List Position := (readCodes 3 0x341160140).map (stepNumber 0xffffffffcccccccc nodeState696)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group696_0 : verifiedNodes 0xffffffffcccccccc target 5 group696_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 1094], .cut 15 [5, 1120, 1127], .cut 34 [133, 3173, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound696 : excluded 0xffffffffcccccccc target 6 nodeState696 :=
  joinSelected (ps := (group696_0States ++ [])) (codes := (readCodes 75 0xd18823d18fa01c71c7d17d18823d17d1792769c0870870c78230870879274d8d18797797f18823797797a23d17797797ba708708f087287918918926d18823a5ca5c4a3000d1791791708749708749785c797ba77971e6d18000d180a3907907000d170874970878071ee7971e679778f)) (by decide) (by decide) (by decide +kernel) (verified_append group696_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group695_0States : List Position := (readCodes 3 0x930430b10).map (stepNumber 0xffffffffcccccccc nodeState695)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group695_0 : verifiedNodes 0xffffffffcccccccc target 6 group695_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [5, 1120, 1127], .cut 12 [5, 1120, 1127], .cut 27 [1093, 1094]] (by decide +kernel)

def nodeState697 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

end Rowsffffffffcccccccch11

end SixInput128114
