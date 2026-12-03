import RowSlice0339

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group624_2States : List Position := (readCodes 9 0xb63a63963863b53a53953853b43).map (stepNumber 0xffffffffcccccccc nodeState624)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group624_2 : verifiedNodes 0xffffffffcccccccc target 6 group624_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [3139], .cut 1 [], .cut 1 [2117, 1157, 3073], .cut 16 [2084, 1124, 3073], .cut 1 [], .cut 181 [3077], .cut 46 [], .cut 46 [], .cut 181 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound624 : excluded 0xffffffffcccccccc target 7 nodeState624 :=
  joinSelected (ps := (group624_0States ++ ([nodeState625] ++ ([nodeState626] ++ (group624_1States ++ (group624_2States ++ [])))))) (codes := (readCodes 243 0x8649268248231c71c78239268238641c71c786669c69cbab1c71c7bab69c69c8661c71c7bab823823866927866866823823bab9279230009269260001c71c70009269260001c71c7000823823000e3be3b000823823000e3be3b000866087000fbb087000866866000fbbfbb0001c71c77973cf3c77971c71c70003cf1cf797823797000a2b82b000823823797a2b797797866797000babba3000866697797bab697797000797ba70004dcba7000ba77970007971d81c71c778f69c78f78f1c71c71d869c1d778f82378f000c3383300082382378fc3378f78f86678f000c7687600086668f78fc7668f78f00078f0000002dc00000000078f00078f78fba77871d87977871d8ba71d878f79778f0e41c71c70a39260a30a31c71c70e4926fa00000000000000000a70a38660a30a30000a30008668666bb0006bb0a30000a30a3000b8f6bb000b8f2ab7977970a3ba7f970a37977972abba72a34b378f78f0a3000f8f0a378f78f4b30004a3)) (by decide) (by decide) (by decide +kernel) (verified_append group624_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState625] from ⟨nodeBound625, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState626] from ⟨nodeBound626, True.intro⟩) (verified_append group624_1 (verified_append group624_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState627 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589743750156, 3233857728, 72057589756382412, 3)

def group627_0States : List Position := (readCodes 2 0x150140).map (stepNumber 0xffffffffcccccccc nodeState627)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group627_0 : verifiedNodes 0xffffffffcccccccc target 6 group627_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1124], .cut 65 [1124, 3075]] (by decide +kernel)

def nodeState628 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group628_0States : List Position := (readCodes 2 0x131150).map (stepNumber 0xffffffffcccccccc nodeState628)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group628_0 : verifiedNodes 0xffffffffcccccccc target 5 group628_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1157, 3073, 1160], .cut 8 [1124, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound628 : excluded 0xffffffffcccccccc target 6 nodeState628 :=
  joinSelected (ps := (group628_0States ++ [])) (codes := (readCodes 84 0x1c769c1c769c69c1c769c1c78238668239239261c79261c7823e3b823e3b866fbb866fbb1c73c71c71cf823797797a23797ba38667977974dcba77971c778f1c71d782378f78fc2378f87686678f78f2dc00078f7877871d878f1c70a31c7f200a38230000a30a70a30a38666bb0a3907907797f177972a378ff0f78f4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group628_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState629 : Position := ([0xc0c0c0c0, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff000c0c0c, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group629_0States : List Position := (readCodes 2 0x131350).map (stepNumber 0xffffffffcccccccc nodeState629)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group629_0 : verifiedNodes 0xffffffffcccccccc target 5 group629_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1124, 3078], .cut 8 [2117, 1157, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound629 : excluded 0xffffffffcccccccc target 6 nodeState629 :=
  joinSelected (ps := (group629_0States ++ [])) (codes := (readCodes 61 0x1c70a31c70e369c1c769c1c70a30e60a39239261c79261c70a36bb0a36bb0e6fbb0e6fbb1c73c71c71cf0a37977972a3797ba30e67977974dcba77971c778f1c71d70a378f78f4a378f0f60e678f78f2dc00078f7877871d878f000)) (by decide) (by decide) (by decide +kernel) (verified_append group629_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group627_1States : List Position := (readCodes 1 0x142).map (stepNumber 0xffffffffcccccccc nodeState627)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group627_1 : verifiedNodes 0xffffffffcccccccc target 6 group627_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound627 : excluded 0xffffffffcccccccc target 7 nodeState627 :=
  joinSelected (ps := (group627_0States ++ ([nodeState628] ++ ([nodeState629] ++ (group627_1States ++ []))))) (codes := (readCodes 87 0x8241c78231c769c1c769c1c78238668239239261c79261c7823e3b823e3b866fbb866fbb1c73c71c71cf79782b823797797ba38667977974dcba77971c778f1c71d778f83382378f78f87686678f78f2dc00078f7877871d878f1c70a31c70e30000a70a38666bb0a30a36bb7970a37972a378f0a378f4a31c769c1c769c000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group627_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState628] from ⟨nodeBound628, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState629] from ⟨nodeBound629, True.intro⟩) (verified_append group627_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def group623_1States : List Position := (readCodes 17 0xb43743a72972a62962a52952b42742b32632741641541441b40).map (stepNumber 0xffffffffcccccccc nodeState623)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group623_1 : verifiedNodes 0xffffffffcccccccc target 7 group623_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [2117], .cut 0 [2117], .cut 7 [2117], .cut 0 [2117], .cut 7 [2117], .cut 3 [2117, 1157], .cut 3 [2117, 1157], .cut 1 [2117, 3205], .cut 3 [2117, 1157], .cut 13 [69, 1157], .cut 6 [2117, 1157], .cut 48 [2117, 1157], .cut 19 [2117, 1157], .cut 45 [2117], .cut 15 [2117, 1157], .cut 1 [2117, 2181], .cut 3 [2117, 1157]] (by decide +kernel)

def nodeState630 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group630_0States : List Position := (readCodes 5 0x53043351350150).map (stepNumber 0xffffffffcccccccc nodeState630)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group630_0 : verifiedNodes 0xffffffffcccccccc target 6 group630_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 1126], .cut 8 [1124], .cut 9 [2117, 2212], .cut 6 [2117, 100, 1157], .cut 6 [2117]] (by decide +kernel)

def nodeState631 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xffffff00cccccc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

def group631_0States : List Position := (readCodes 3 0x341340140).map (stepNumber 0xffffffffcccccccc nodeState631)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group631_0 : verifiedNodes 0xffffffffcccccccc target 5 group631_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179], .cut 8 [1124, 3170], .cut 9 [2117, 2212, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound631 : excluded 0xffffffffcccccccc target 6 nodeState631 :=
  joinSelected (ps := (group631_0States ++ [])) (codes := (readCodes 24 0x1c73c71c71cf9238238238667977974dcc7a8231d81d83d80000a30a3823000823000823)) (by decide) (by decide) (by decide +kernel) (verified_append group631_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound630 : excluded 0xffffffffcccccccc target 7 nodeState630 :=
  joinSelected (ps := (group630_0States ++ ([nodeState631] ++ []))) (codes := (readCodes 49 0x8241c78231c71c73c71c71cf823000823b2769c1c769c1c7823866823923ba31c749c1c74dc4dcc7a8234dc7977974dc0008664dc4dc000ba71d81d83d80000a30a3ba7000ba7000ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group630_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState631] from ⟨nodeBound631, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group623_2States : List Position := (readCodes 15 0x974874b64a64964864b54a54954854b73873a63963a53).map (stepNumber 0xffffffffcccccccc nodeState623)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group623_2 : verifiedNodes 0xffffffffcccccccc target 7 group623_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1157], .cut 1 [2117, 1157], .cut 40 [2117, 1157], .cut 41 [2117, 1157], .cut 42 [2117], .cut 6 [2117, 100], .cut 13 [69], .cut 13 [69], .cut 6 [2117, 3172], .cut 1 [2117], .cut 1 [2117, 1157], .cut 16 [2084, 1124], .cut 1 [2117], .cut 34 [2117], .cut 45 [2117]] (by decide +kernel)

def nodeState632 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

end Rowsffffffffcccccccch11

end SixInput128114
