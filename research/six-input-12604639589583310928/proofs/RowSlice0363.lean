import RowSlice0362

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState743 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group743_0States : List Position := (readCodes 2 0x262162).map (stepNumber 0xffffffffcccccccc nodeState743)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group743_0 : verifiedNodes 0xffffffffcccccccc target 6 group743_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [1061], .cut 8 [1061]] (by decide +kernel)

def nodeState744 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5050505040404040, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound744 : excluded 0xffffffffcccccccc target 6 nodeState744 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c769c82369c8638239279278234d88234d89277977974dca2378f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group743_1States : List Position := (readCodes 7 0x274074364264164064254).map (stepNumber 0xffffffffcccccccc nodeState743)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group743_1 : verifiedNodes 0xffffffffcccccccc target 6 group743_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061, 3107], .cut 8 [1061], .cut 8 [1061, 1059], .cut 8 [1061], .cut 8 [1061, 3107], .cut 26 [3, 1094], .cut 27 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound743 : excluded 0xffffffffcccccccc target 7 nodeState743 :=
  joinSelected (ps := (group743_0States ++ ([nodeState744] ++ (group743_1States ++ [])))) (codes := (readCodes 34 0x1c769c82369c86382392792782369c00069c0000000000000008230008230000874dc0000004dc1d878f78f1d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group743_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState744] from ⟨nodeBound744, True.intro⟩) (verified_append group743_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState745 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230531523718941900, 1152657617735912652, 3689348817318890700, 0)

def group745_0States : List Position := (readCodes 7 0xc31f30730e30d30530c30).map (stepNumber 0xffffffffcccccccc nodeState745)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group745_0 : verifiedNodes 0xffffffffcccccccc target 6 group745_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [1058, 160], .cut 1 [1061], .cut 1 [1091, 1094, 1], .cut 78 [34], .cut 1 [], .cut 1 [1091, 1094, 1], .cut 102 [1061, 3]] (by decide +kernel)

def nodeState746 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0x333ffff0ccccccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230809476822518988, 281470681795788, 230531523718941900, 1)

def group746_0States : List Position := (readCodes 2 0x340040).map (stepNumber 0xffffffffcccccccc nodeState746)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group746_0 : verifiedNodes 0xffffffffcccccccc target 5 group746_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [2146, 1094, 3073], .cut 48 [1091, 1094, 1, 3304]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound746 : excluded 0xffffffffcccccccc target 6 nodeState746 :=
  joinSelected (ps := (group746_0States ++ [])) (codes := (readCodes 52 0x4980870870c71c77a01c77a0087f3b087f3b1c73cf1c73cf08728f087923c331c73cf1c73cf0874dc087287f374dc4dcf378234dc4dca231c729c1c71d708709708748778f8231d8000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group746_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState747 : Position := ([0xcccccccc, 0xfccc0000c000, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 277953103577088, 281470681795788, 230531523718941900, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound747 : excluded 0xffffffffcccccccc target 6 nodeState747 :=
  joinSelected (ps := []) (codes := (readCodes 51 0x4980870870c71c73cf1c73cf087b2b087b2b1c73cf1c73cf0874dc0872877977974dcb271c729c1c71d70870970874878333cf1c73cf1c7b2b087b2b087823b274dcb274dc78f907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def nodeState748 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33300000ccc0000, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 230528006140723200, 281470681795788, 230531523718941900, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound748 : excluded 0xffffffffcccccccc target 6 nodeState748 :=
  joinSelected (ps := []) (codes := (readCodes 50 0x4980870870c71c73cf1c73cf08728f08792369c1c769c1c7497087497087c331c73cf1c73cf0874dc0872878234dc4dca23b274dc4dcb271c778f1c769c08749708778f1d8907d17d17907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group745_1States : List Position := (readCodes 8 0xf43e43d43c43f32e32d32c32).map (stepNumber 0xffffffffcccccccc nodeState745)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group745_1 : verifiedNodes 0xffffffffcccccccc target 6 group745_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 3], .cut 8 [1061, 3], .cut 8 [1061, 3], .cut 80 [1060, 3], .cut 8 [1061, 3], .cut 8 [1061, 3], .cut 8 [1061, 3], .cut 29 [1091]] (by decide +kernel)

def nodeState749 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x111011104440444, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 76843841239647300, 230531523718941900, 6148914690950186052, 0)

def group749_0States : List Position := (readCodes 4 0x232132231131).map (stepNumber 0xffffffffcccccccc nodeState749)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group749_0 : verifiedNodes 0xffffffffcccccccc target 5 group749_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1091, 1094, 1], .cut 33 [1091, 1094, 1], .cut 26 [1091, 1094, 1], .cut 8 [2051, 1094, 4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound749 : excluded 0xffffffffcccccccc target 6 nodeState749 :=
  joinSelected (ps := (group749_0States ++ [])) (codes := (readCodes 25 0x4d80870873cf8643cf8631c70874d80874d88234dc0000004dc78f00000078fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group749_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState750 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x577757774ccc4ccc], 6302602373429480652, 230531523718941900, 6148914690950186052, 1)

def group750_0States : List Position := (readCodes 4 0x364064362062).map (stepNumber 0xffffffffcccccccc nodeState750)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group750_0 : verifiedNodes 0xffffffffcccccccc target 5 group750_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 3], .cut 77 [1061, 4], .cut 36 [1091, 1094, 1], .cut 8 [1061, 3, 3140]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound750 : excluded 0xffffffffcccccccc target 6 nodeState750 :=
  joinSelected (ps := (group750_0States ++ [])) (codes := (readCodes 24 0x3cf0000870870004980870870c78641c78230004dc4dc0003e078f78f3e03ee9079073ee)) (by decide) (by decide) (by decide +kernel) (verified_append group750_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group745_2States : List Position := (readCodes 1 0xe53).map (stepNumber 0xffffffffcccccccc nodeState745)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group745_2 : verifiedNodes 0xffffffffcccccccc target 6 group745_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 38 [1061, 4]] (by decide +kernel)

def nodeState751 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33303330ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5444544440004000, 0x5555555544444444], 6072070849710538752, 230531523718941900, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound751 : excluded 0xffffffffcccccccc target 6 nodeState751 :=
  joinSelected (ps := []) (codes := (readCodes 22 0x3cf4980870870c7087b2bb2b0878234dcb27b274dc1d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound745 : excluded 0xffffffffcccccccc target 7 nodeState745 :=
  joinSelected (ps := (group745_0States ++ ([nodeState746] ++ ([nodeState747] ++ ([nodeState748] ++ (group745_1States ++ ([nodeState749] ++ ([nodeState750] ++ (group745_2States ++ ([nodeState751] ++ [])))))))))) (codes := (readCodes 80 0x8641c71c70008233cf3cf0008231c71c70008643cf3cf000927087087000823b2b28f000823087087000927b2b923000b278237970004dca2b7970004dc8234dc000b27a2ba2300078f82378f0001d8c331d80001d88231d800078fc3378f000b0f000b0f000907823907000907000907000b0f823b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group745_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState746] from ⟨nodeBound746, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState747] from ⟨nodeBound747, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState748] from ⟨nodeBound748, True.intro⟩) (verified_append group745_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState749] from ⟨nodeBound749, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState750] from ⟨nodeBound750, True.intro⟩) (verified_append group745_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState751] from ⟨nodeBound751, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
