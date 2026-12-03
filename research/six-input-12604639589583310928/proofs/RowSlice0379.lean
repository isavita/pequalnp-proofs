import RowSlice0378

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group837_0States : List Position := (readCodes 11 0x652552452b51751b41641750650550450).map (stepNumber 0xffffffffcccccccc nodeState837)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group837_0 : verifiedNodes 0xffffffffcccccccc target 6 group837_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [5, 1088], .cut 48 [5, 1088, 1223], .cut 0 [5, 1088], .cut 48 [5, 1088, 3271], .cut 82 [5, 3136], .cut 82 [5, 3136], .cut 200 [5, 1088], .cut 82 [5, 3136], .cut 8 [5, 1088], .cut 82 [5, 3136], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState838 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3300ff004400cc00, 0x3333333344444444, 0x5555555544444444], 3675217672540310528, 71777214291247308, 3689573991573671116, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound838 : excluded 0xffffffffcccccccc target 6 nodeState838 :=
  joinSelected (ps := []) (codes := (readCodes 37 0x1c71c7823863b2e926b2e926a2b823a2b8234d80870874d84d80870874d808728f28f0874dcb2e9264dc7971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState839 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3030f0f04040c0c, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 217033764210215948, 1085102592520621068, 3689573991573671116, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound839 : excluded 0xffffffffcccccccc target 6 nodeState839 :=
  joinSelected (ps := []) (codes := (readCodes 29 0x1c71c78238634d8926e3a4d8e3a926e3a926823927823927087797c7ac7a79778f2dca7a78f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group837_1States : List Position := (readCodes 9 0xb65a65965865b54754753653553).map (stepNumber 0xffffffffcccccccc nodeState837)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group837_1 : verifiedNodes 0xffffffffcccccccc target 6 group837_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [5, 1088], .cut 177 [5, 1088], .cut 13 [5, 1088], .cut 62 [2084], .cut 82 [5, 3136], .cut 7 [5, 1088], .cut 48 [5, 1088, 1094], .cut 48 [2052, 38, 1120], .cut 7 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound837 : excluded 0xffffffffcccccccc target 7 nodeState837 :=
  joinSelected (ps := (group837_0States ++ ([nodeState838] ++ ([nodeState839] ++ (group837_1States ++ []))))) (codes := (readCodes 144 0x926926000fc0fc0000926926000fc0fc08649261c7823bb01c7823926823864bb0863000000c334d8e3a4d8087926087087e3a0874d89264d84d80004d80870000870870000874d80004d84d88234d80879270870878230874d89274d84dc9264dc797b2e7977979267974dcb2e4dc4dc0004dc7970007977970007974dc0004dc4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f287a7a92692678fd3678f78f92678fa7ad36d260000001d800082382378f00078f4f40004f49070009079070009074f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group837_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState838] from ⟨nodeBound838, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState839] from ⟨nodeBound839, True.intro⟩) (verified_append group837_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState840 : Position := ([0xcccccccc, 0xcccc00008888, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 225176545429640, 281470681795788, 3689348815028241476, 2)

def group840_0States : List Position := (readCodes 11 0x841b31a31931831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState840)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group840_0 : verifiedNodes 0xffffffffcccccccc target 6 group840_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [5, 1088], .cut 19 [1157, 38, 1120], .cut 15 [5, 1088], .cut 19 [3205, 38, 1120], .cut 60 [5, 1088], .cut 62 [36], .cut 3 [5, 1088], .cut 4 [5, 1088], .cut 3 [5, 1088, 2054], .cut 3 [5, 1088], .cut 6 [5, 1088]] (by decide +kernel)

def nodeState841 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0fcfcf0c0c8c8c, 0x3333333344444444, 0x5555555544444444], 1085314523386907788, 225176545429640, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound841 : excluded 0xffffffffcccccccc target 6 nodeState841 :=
  joinSelected (ps := []) (codes := (readCodes 61 0x69c69c823863bb0926bb0926823d37823927e3a926bab926823827823bab0874dc7977974dc4dc7977974dc7974dc4dc7977974dc4dc7972dc78f78f2dc2dc78f78f2dc78f1d82dc78f78f2dc2dc78f787787ba778f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group840_1States : List Position := (readCodes 9 0x752b61a61961861951551b41a41).map (stepNumber 0xffffffffcccccccc nodeState840)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group840_1 : verifiedNodes 0xffffffffcccccccc target 6 group840_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [5, 1088, 2054], .cut 6 [5, 1088], .cut 82 [5, 3136], .cut 82 [5, 3136], .cut 2 [5, 1088], .cut 19 [5, 1088, 1094], .cut 19 [2052, 38, 1120], .cut 201 [5, 1088], .cut 47 [4, 1088]] (by decide +kernel)

def nodeState842 : Position := ([0xcccccccc, 0xcccc00008888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333000044440000, 0x3333333344444444, 0x5555555544444444], 3689292520891875328, 281470681795788, 3689348815028241476, 3)

def nodeState843 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3333cccc44448888, 0x5555555544444444], 3689517697437304968, 225176545429640, 3689292520891875328, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound843 : excluded 0xffffffffcccccccc target 5 nodeState843 :=
  joinSelected (ps := []) (codes := (readCodes 44 0x1d878f78f1d81d71d7c23c6378f1d878f1d84d80870874d80874870970874d80870874d84dc7977974dc1d878f7877874dc7977974dc08708f087287907917d07907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound842 : excluded 0xffffffffcccccccc target 6 nodeState842 :=
  joinSelected (ps := ([nodeState843] ++ [])) (codes := (readCodes 42 0x29c29c926faed2678f78f926c334d80870874d84d80870874d80874870970874dc7977974dc4dc7977974dc4dc78f78778708708f087287000907917d07907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState843] from ⟨nodeBound843, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound840 : excluded 0xffffffffcccccccc target 7 nodeState840 :=
  joinSelected (ps := (group840_0States ++ ([nodeState841] ++ (group840_1States ++ ([nodeState842] ++ []))))) (codes := (readCodes 141 0xc7492669cc33bb069cc33926926c74bb0bb04d8e3a4d8087926087087e3a0874d89264d84d8c334d8087d37087087c330874d8d374d84dc9264dc797b2e7977979267974dcb2e4dc4dcc334dc797e3b797797c337974dce3b4dc7970870874dc28f08f4dc08708779728f287a7a92692678fd3678f78f92678fa7ad36d26000000833000bb0bb0000926926000bb0bb0000926926000000823000babbab000087087000babbab000087087000ba7ba7000797797000ba7ba70007977970000001d89070009070e40000e40e40000e4907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group840_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState841] from ⟨nodeBound841, True.intro⟩) (verified_append group840_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState842] from ⟨nodeBound842, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState844 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333000044440000, 0x3333333344444444, 0x5555555544444444], 3689292520891875328, 281470681795788, 3689348815028241476, 3)

def group844_0States : List Position := (readCodes 9 0x442a61961941541740640540440).map (stepNumber 0xffffffffcccccccc nodeState844)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group844_0 : verifiedNodes 0xffffffffcccccccc target 6 group844_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [5, 1088, 3078], .cut 48 [5, 1088], .cut 34 [5, 1088], .cut 1 [3108, 38, 1120], .cut 82 [5, 3136], .cut 82 [5, 3136], .cut 200 [5, 1088], .cut 15 [5, 1088, 3078], .cut 81 [5, 1088]] (by decide +kernel)

def nodeState845 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x33ff00ff44cc00cc, 0x5555555544444444], 3746714511366422732, 71777214291247308, 3689292520891875328, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound845 : excluded 0xffffffffcccccccc target 6 nodeState845 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x926b2e926b2e1c71c7823863a2b823823a2b4d80870874d828f08708728f4d80870874d8926797797b2e4dc823797797a2b2dc1d878f78fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group844_1States : List Position := (readCodes 12 0xb64a64964864b54754743643543443742642).map (stepNumber 0xffffffffcccccccc nodeState844)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group844_1 : verifiedNodes 0xffffffffcccccccc target 6 group844_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [5, 1088], .cut 43 [5, 1088], .cut 117 [5, 1088], .cut 13 [5, 1088], .cut 117 [5, 1088], .cut 13 [5, 1088], .cut 200 [5, 1088], .cut 62 [36], .cut 48 [5, 1088, 3078], .cut 48 [5, 1088], .cut 48 [5, 1088], .cut 34 [5, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
