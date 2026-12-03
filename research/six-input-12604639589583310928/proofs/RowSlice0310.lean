import RowSlice0309

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState450 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group450_0States : List Position := (readCodes 2 0xb50750).map (stepNumber 0xffffffffcccccccc nodeState450)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group450_0 : verifiedNodes 0xffffffffcccccccc target 6 group450_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1125], .cut 12 [1125, 1094]] (by decide +kernel)

def nodeState451 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group451_0States : List Position := (readCodes 2 0x32030).map (stepNumber 0xffffffffcccccccc nodeState451)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group451_0 : verifiedNodes 0xffffffffcccccccc target 5 group451_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1152, 1127], .cut 13 [69, 1152, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound451 : excluded 0xffffffffcccccccc target 6 nodeState451 :=
  joinSelected (ps := (group451_0States ++ [])) (codes := (readCodes 61 0x1c70a31c70e369c1c769c1c70a30e60a39231c77971c77980a37977976bb797fbb0e67971c769c1c769c0a30ab0a32a3ba3ba30e62e67974dc7970001c769c1c71d70a31d81d84a31d80f60e61d8787ba71d81d8bb7797907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group451_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group450_1States : List Position := (readCodes 14 0x862b52852a42942b32732b51851731631531431721).map (stepNumber 0xffffffffcccccccc nodeState450)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group450_1 : verifiedNodes 0xffffffffcccccccc target 6 group450_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1152, 1127], .cut 4 [2117, 1094], .cut 147 [2117, 1094], .cut 4 [2117, 1094], .cut 82 [2117, 3142], .cut 29 [2113, 1152], .cut 29 [2113, 1152], .cut 8 [2117, 1094], .cut 68 [2117, 1094], .cut 68 [2117, 1094], .cut 8 [2117, 1152, 1127], .cut 81 [2117, 1152, 1127], .cut 68 [2117, 1094], .cut 41 [2117, 1152, 1127]] (by decide +kernel)

def nodeState452 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group452_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState452)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group452_0 : verifiedNodes 0xffffffffcccccccc target 5 group452_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound452 : excluded 0xffffffffcccccccc target 6 nodeState452 :=
  joinSelected (ps := (group452_0States ++ [])) (codes := (readCodes 45 0x1cf1c70a31c70e37972ab7970a30a61c7bab1c70e6797bab7970a30e60a39231c749c1c74dc7970007974dc0a34dc4dc2e40e64dc4dc2e61d878f78778790790f797907)) (by decide) (by decide) (by decide +kernel) (verified_append group452_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group450_2States : List Position := (readCodes 12 0xb63a63963863b53a53953853b43a43943843).map (stepNumber 0xffffffffcccccccc nodeState450)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group450_2 : verifiedNodes 0xffffffffcccccccc target 6 group450_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 100, 1127], .cut 9 [2117, 1094], .cut 8 [2117, 1094], .cut 1 [2117, 3172, 1127], .cut 81 [2117, 1094], .cut 1 [2117, 1094, 1191], .cut 40 [2117, 3206, 1127], .cut 12 [3107, 1094], .cut 17 [1061], .cut 46 [2117, 1094], .cut 104 [2117, 1094], .cut 68 [2117, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound450 : excluded 0xffffffffcccccccc target 7 nodeState450 :=
  joinSelected (ps := (group450_0States ++ ([nodeState451] ++ (group450_1States ++ ([nodeState452] ++ (group450_2States ++ [])))))) (codes := (readCodes 174 0xe41c71c70a3bb00a30a31c71c70e4bb00e30e669c69cbab1c71c7bab69c69c0e61c71c7bab0a30a30e69270e60e60a30a3bab9279230001c71c700069c69c0001c71c700069c69c0000a30a30002ab2ab0000a30a30002ab2ab0000e60e6000babbab0000e60e6000babbab0001c71c77973cf3c77971c71c70003cf1cf0000a30a37972ab7977970a37970002ab2ab7970e6797000babbab0000e60e6797bab7970000004dc1d81c71c778f69c78f78f1c71c71d869c1d70000a30a378f4b378f78f0a378f0004b34a378f0e678f2dc4f62dc2dc0e62dc78f4f678f2dc0002dc78f00078f78f00078f2dc0002dc78f0007871d87977871d80001d878f79778f0000001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group450_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState451] from ⟨nodeBound451, True.intro⟩) (verified_append group450_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState452] from ⟨nodeBound452, True.intro⟩) (verified_append group450_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState453 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group453_0States : List Position := (readCodes 1 0x360).map (stepNumber 0xffffffffcccccccc nodeState453)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group453_0 : verifiedNodes 0xffffffffcccccccc target 6 group453_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1125]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound453 : excluded 0xffffffffcccccccc target 7 nodeState453 :=
  joinSelected (ps := (group453_0States ++ [])) (codes := (readCodes 63 0x1c78231c786369c1c769c1c78238668239231c769c1c769c823a2b823a2b866bab866bab1c73c71c71cf823797797a2b797bab8667974dc1c778f1c71d782378f78fc2378f2dc2dc78f2dc78f78f2dc7877871d878f1c79261c7e1c0a3000)) (by decide) (by decide) (by decide +kernel) (verified_append group453_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group444_3States : List Position := (readCodes 1 0x961).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_3 : verifiedNodes 0xffffffffcccccccc target 7 group444_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2084, 1120]] (by decide +kernel)

def nodeState454 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group454_0States : List Position := (readCodes 3 0x43240040).map (stepNumber 0xffffffffcccccccc nodeState454)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group454_0 : verifiedNodes 0xffffffffcccccccc target 6 group454_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [69, 1152], .cut 13 [69, 1152], .cut 13 [69, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound454 : excluded 0xffffffffcccccccc target 7 nodeState454 :=
  joinSelected (ps := (group454_0States ++ [])) (codes := (readCodes 65 0x8241c78231c769c1c769c1c78238668239231c77971c7798797e3b823797797fbb8667971c769c1c769c82382b823a23ba3ba3866a667974dc7970001c769c1c71d71d88338231d81d88768661d8787ba71d81d8bb77970a37976bb797000797000)) (by decide) (by decide) (by decide +kernel) (verified_append group454_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group444_4States : List Position := (readCodes 12 0x873a63963a53953b43743742642542442732).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_4 : verifiedNodes 0xffffffffcccccccc target 7 group444_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2117, 1152], .cut 4 [2117], .cut 147 [2117], .cut 4 [2117], .cut 82 [2117], .cut 8 [2117], .cut 68 [2117], .cut 68 [2117], .cut 8 [2117, 1152], .cut 1 [2117, 1152], .cut 40 [2117, 1152], .cut 41 [2117, 1152]] (by decide +kernel)

def nodeState455 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ffc0ccc0cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group455_0States : List Position := (readCodes 3 0x263260060).map (stepNumber 0xffffffffcccccccc nodeState455)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group455_0 : verifiedNodes 0xffffffffcccccccc target 6 group455_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [3], .cut 112 [2117, 1152], .cut 27 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound455 : excluded 0xffffffffcccccccc target 7 nodeState455 :=
  joinSelected (ps := (group455_0States ++ [])) (codes := (readCodes 49 0x1cf8241c78231c7823797a2b7978261c7bab1c7866797bab7978238668239231c749c1c74dc7970007974dc4dca2b8234dc8664dc4dca661d878f7877877972ab7970a3797000797000)) (by decide) (by decide) (by decide +kernel) (verified_append group455_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group444_5States : List Position := (readCodes 12 0xb74a74974874b64a64964864b54a54954854).map (stepNumber 0xffffffffcccccccc nodeState444)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group444_5 : verifiedNodes 0xffffffffcccccccc target 7 group444_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 100], .cut 9 [2117], .cut 8 [2117], .cut 1 [2117, 3172], .cut 1 [2117], .cut 1 [2117, 1152], .cut 40 [2117, 1152], .cut 1 [2117], .cut 17 [], .cut 46 [2117], .cut 104 [2117], .cut 68 [2117]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
