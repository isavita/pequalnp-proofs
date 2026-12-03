import RowSlice0344

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group647_1States : List Position := (readCodes 14 0x564b73773b63663772672572472771671571471b70).map (stepNumber 0xffffffffcccccccc nodeState647)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group647_1 : verifiedNodes 0xffffffffcccccccc target 7 group647_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [2117], .cut 136 [2117], .cut 36 [2117], .cut 35 [2117], .cut 36 [2117], .cut 3 [2117, 37], .cut 45 [2117], .cut 3 [2117, 2085], .cut 108 [2117], .cut 56 [2117], .cut 106 [2117], .cut 1 [2117, 3108], .cut 106 [2117], .cut 27 [2117, 3108]] (by decide +kernel)

def nodeState654 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound654 : excluded 0xffffffffcccccccc target 7 nodeState654 :=
  joinSelected (ps := []) (codes := (readCodes 30 0x3cfa2c69c82369c8231c79261c769c82669ca6ebab1c77971c71cf1c778f1c71d71c79261c70a31c79261c7926)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)

def group647_2States : List Position := (readCodes 10 0xb76776775675575475774674574474).map (stepNumber 0xffffffffcccccccc nodeState647)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group647_2 : verifiedNodes 0xffffffffcccccccc target 7 group647_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [2117], .cut 27 [2117], .cut 46 [2117], .cut 27 [2117], .cut 1 [2117], .cut 1 [2117, 1060], .cut 1 [2117], .cut 16 [2084, 1059], .cut 1 [2117, 2084], .cut 56 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound647 : excluded 0xffffffffcccccccc target 8 nodeState647 :=
  joinSelected (ps := (group647_0States ++ ([nodeState648] ++ ([nodeState652] ++ (group647_1States ++ ([nodeState654] ++ (group647_2States ++ []))))))) (codes := (readCodes 108 0x3cfa6c000a6c823000823823000823a6c000a6c8649268248231c71c78239268238641c71c7a6e000a6e866000866866000866a6e000a6e866000826bab1c71c7bab000bab8661c71c7bab823823866927866866823823bab9279230000004dc0001c71c77970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec0a30000a30a30000a32ec0002ec000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group647_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState648] from ⟨nodeBound648, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState652] from ⟨nodeBound652, True.intro⟩) (verified_append group647_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState654] from ⟨nodeBound654, True.intro⟩) (verified_append group647_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))

def group401_14States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_14 : verifiedNodes 0xffffffffcccccccc target 8 group401_14States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2117]] (by decide +kernel)

def nodeState655 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group655_0States : List Position := (readCodes 25 0x664564464963563762662562462761661561461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffcccccccc nodeState655)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group655_0 : verifiedNodes 0xffffffffcccccccc target 7 group655_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [], .cut 69 [2117], .cut 69 [3075], .cut 58 [], .cut 17 [], .cut 58 [], .cut 112 [], .cut 112 [2117], .cut 112 [3075], .cut 68 [], .cut 68 [2117], .cut 68 [3], .cut 69 [2117], .cut 9 [2117], .cut 112 [2117], .cut 9 [2117], .cut 3 [2117, 37], .cut 34 [2117], .cut 3 [2117, 2085], .cut 34 [2117], .cut 1 [2117, 1060], .cut 106 [2117], .cut 26 [2117], .cut 58 [2117], .cut 26 [2117]] (by decide +kernel)

def group655_1States : List Position := (readCodes 2 0x574764).map (stepNumber 0xffffffffcccccccc nodeState655)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group655_1 : verifiedNodes 0xffffffffcccccccc target 7 group655_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [69], .cut 27 [2117, 1060]] (by decide +kernel)

def nodeState656 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group656_0States : List Position := (readCodes 1 0x176).map (stepNumber 0xffffffffcccccccc nodeState656)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group656_0 : verifiedNodes 0xffffffffcccccccc target 6 group656_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound656 : excluded 0xffffffffcccccccc target 7 nodeState656 :=
  joinSelected (ps := (group656_0States ++ [])) (codes := (readCodes 29 0x1c73cf0001c782369ca2b69c8231c79261c7bab1c73c71c749c1c778f1c71d71c79261c70a31c79261c7926)) (by decide) (by decide) (by decide +kernel) (verified_append group656_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group655_2States : List Position := (readCodes 6 0xb76776765665565465).map (stepNumber 0xffffffffcccccccc nodeState655)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group655_2 : verifiedNodes 0xffffffffcccccccc target 7 group655_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117], .cut 16 [2084, 3107], .cut 1 [2117], .cut 1 [2117, 3108], .cut 41 [2117], .cut 1 [2117, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound655 : excluded 0xffffffffcccccccc target 8 nodeState655 :=
  joinSelected (ps := (group655_0States ++ (group655_1States ++ ([nodeState656] ++ (group655_2States ++ []))))) (codes := (readCodes 102 0x3cf8649268248231c71c78239268238641c71c7823000823a2b000a2ba2b000a2b823000823866000826bab1c71c7bab000bab8661c71c7866000866bab000babbab000bab866000866bab823823866927866866823823bab9279230000007971d80001d878f00078f78f00078f1d80001d80a30000a32ab0002ab2ab0002ab0a30000a3000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group655_0 (verified_append group655_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState656] from ⟨nodeBound656, True.intro⟩) (verified_append group655_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group401_15States : List Position := (readCodes 6 0xd64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState401)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group401_15 : verifiedNodes 0xffffffffcccccccc target 8 group401_15States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2117], .cut 24 [2117], .cut 25 [2117], .cut 24 [2117], .cut 26 [2117], .cut 27 [2117]] (by decide +kernel)

def nodeState657 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group657_0States : List Position := (readCodes 25 0xb75775974574b64a64964864b54754743643543443742642542442741641541441940540140).map (stepNumber 0xffffffffcccccccc nodeState657)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group657_0 : verifiedNodes 0xffffffffcccccccc target 7 group657_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1093], .cut 17 [], .cut 26 [1093], .cut 12 [], .cut 36 [2117], .cut 26 [2117], .cut 36 [2117], .cut 6 [2117], .cut 170 [69], .cut 6 [2117], .cut 6 [2117, 2083], .cut 56 [2117], .cut 171 [2116], .cut 56 [2117], .cut 46 [2117], .cut 26 [2117], .cut 1 [2117, 35], .cut 64 [2117, 67], .cut 16 [2084, 2082], .cut 66 [2117, 2083], .cut 64 [2117, 3139], .cut 27 [2117], .cut 1 [2117, 1059], .cut 26 [2117], .cut 26 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound657 : excluded 0xffffffffcccccccc target 8 nodeState657 :=
  joinSelected (ps := (group657_0States ++ [])) (codes := (readCodes 72 0x8649268648231c71c78239268238641c71c700000082600000069c0008648640008238230008648640008238230000008667970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f0a30000a30e40000e40e40000e40a30000a3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group657_0 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))

def nodeState658 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group658_0States : List Position := (readCodes 18 0x661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffcccccccc nodeState658)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group658_0 : verifiedNodes 0xffffffffcccccccc target 7 group658_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 12 [5], .cut 26 [5], .cut 36 [], .cut 36 [2117], .cut 36 [1088], .cut 36 [2112], .cut 12 [2053], .cut 27 [], .cut 36 [1093], .cut 72 [2117], .cut 26 [3077], .cut 12 [5], .cut 65 [], .cut 65 [], .cut 59 [3234], .cut 12 [2053], .cut 12 [2053]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
