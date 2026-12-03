import RowSlice0317

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group456_11States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_11 : verifiedNodes 0xffffffffcccccccc target 7 group456_11States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2117, 1088]] (by decide +kernel)

def nodeState499 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group499_0States : List Position := (readCodes 15 0x563753653553453952552751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState499)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group499_0 : verifiedNodes 0xffffffffcccccccc target 6 group499_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [2117, 1088], .cut 9 [2117, 1088], .cut 112 [2117, 1088], .cut 9 [2117, 1088], .cut 3 [4, 2150, 1120], .cut 34 [2117, 1088], .cut 3 [2052, 2150, 1120], .cut 34 [2117, 1088], .cut 1 [2117, 1088, 1093], .cut 106 [2117, 1088], .cut 26 [2117, 1088], .cut 58 [2117, 1088], .cut 26 [2117, 1088], .cut 55 [69, 1088], .cut 27 [2117, 1088, 1093]] (by decide +kernel)

def nodeState500 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group500_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState500)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group500_0 : verifiedNodes 0xffffffffcccccccc target 5 group500_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound500 : excluded 0xffffffffcccccccc target 6 nodeState500 :=
  joinSelected (ps := (group500_0States ++ [])) (codes := (readCodes 25 0x1c73cf0001c782369ca2b69c1c79271c7823bab1c73c71c749c1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (verified_append group500_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group499_1States : List Position := (readCodes 2 0x554454).map (stepNumber 0xffffffffcccccccc nodeState499)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group499_1 : verifiedNodes 0xffffffffcccccccc target 6 group499_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 152 [2117, 1088], .cut 17 [1058]] (by decide +kernel)

def nodeState501 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2233223380c080c0, 0x33333333c0c0c0c0, 0x5555555544444444], 2464351025700569280, 3689348817116774592, 6124988952853103616, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound501 : excluded 0xffffffffcccccccc target 6 nodeState501 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c769c1c769c1c769c1c73cf823bab866866bab797797c7a4dc78f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group499_2States : List Position := (readCodes 1 0x754).map (stepNumber 0xffffffffcccccccc nodeState499)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group499_2 : verifiedNodes 0xffffffffcccccccc target 6 group499_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [2117, 1088]] (by decide +kernel)

def nodeState502 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111140404040, 0x33333333c0c0c0c0, 0x5500550044004400], 1229782939038924864, 3689348817116774592, 6148914690950186052, 0)

def group502_0States : List Position := (readCodes 2 0x164143).map (stepNumber 0xffffffffcccccccc nodeState502)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group502_0 : verifiedNodes 0xffffffffcccccccc target 5 group502_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 135 [2050, 1091], .cut 8 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound502 : excluded 0xffffffffcccccccc target 6 nodeState502 :=
  joinSelected (ps := (group502_0States ++ [])) (codes := (readCodes 21 0x1c73cf0001c78238261c70001c71c73c71c749c1c778f1c71d71c79071c7d18)) (by decide) (by decide) (by decide +kernel) (verified_append group502_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState503 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222280808080, 0x33333333c0c0c0c0, 0x5500550044004400], 2459565878077849728, 3689348817116774592, 6148914690950186052, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound503 : excluded 0xffffffffcccccccc target 6 nodeState503 :=
  joinSelected (ps := []) (codes := (readCodes 18 0x3cf863bab1c78261c71c7c7a1c73c71c71d71c778f1c7d181c7907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group499_3States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState499)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group499_3 : verifiedNodes 0xffffffffcccccccc target 6 group499_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2117, 1088], .cut 1 [3, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound499 : excluded 0xffffffffcccccccc target 7 nodeState499 :=
  joinSelected (ps := (group499_0States ++ ([nodeState500] ++ (group499_1States ++ ([nodeState501] ++ (group499_2States ++ ([nodeState502] ++ ([nodeState503] ++ (group499_3States ++ []))))))))) (codes := (readCodes 90 0x3cf8641c71c78230008238231c71c7864000863823000823a2b000a2ba2b000a2b823000823866000826bab1c71c7bab000bab8661c71c7866000866bab000babbab000bab866000866bab823823866927866866823087bab9270870000007971d80001d878f00078f78f00078f1d80001d8907000907b0f000b0fb0f000b0f907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group499_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState500] from ⟨nodeBound500, True.intro⟩) (verified_append group499_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState501] from ⟨nodeBound501, True.intro⟩) (verified_append group499_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState502] from ⟨nodeBound502, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState503] from ⟨nodeBound503, True.intro⟩) (verified_append group499_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group456_12States : List Position := (readCodes 6 0xd53c53f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_12 : verifiedNodes 0xffffffffcccccccc target 7 group456_12States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [2117, 1088], .cut 65 [1058], .cut 25 [2117, 1088], .cut 24 [2117, 1088], .cut 26 [2117, 1088], .cut 27 [2117, 1088]] (by decide +kernel)

def nodeState504 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group504_0States : List Position := (readCodes 22 0xb64764963563b53a53953853b43743732632532432731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState504)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group504_0 : verifiedNodes 0xffffffffcccccccc target 6 group504_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 36 [2117, 1088], .cut 26 [2117, 1088], .cut 36 [2117, 1088], .cut 6 [2117, 1088], .cut 170 [69, 1088], .cut 6 [2117, 1088], .cut 6 [2050, 2150, 1120], .cut 56 [2117, 1088], .cut 171 [2116, 1088], .cut 56 [2117, 1088], .cut 46 [2117, 1088], .cut 26 [2117, 1088], .cut 1 [2, 2150, 1120], .cut 64 [34, 2150, 1120], .cut 17 [1058], .cut 66 [2050, 2150, 1120], .cut 66 [2117, 1088], .cut 27 [2117, 1088], .cut 1 [2117, 1088, 1092], .cut 26 [2117, 1088], .cut 26 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound504 : excluded 0xffffffffcccccccc target 7 nodeState504 :=
  joinSelected (ps := (group504_0States ++ [])) (codes := (readCodes 69 0x8641c71c7823bb08238231c71c7864bb086400000082600000069c0008648640008238230008648640008238230000008667970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f9070009070e40000e40e40000e4907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group504_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState505 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group505_0States : List Position := (readCodes 20 0xb65765754654554454953553752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState505)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group505_0 : verifiedNodes 0xffffffffcccccccc target 6 group505_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1094], .cut 65 [1058], .cut 12 [2053, 1094], .cut 72 [2117, 1088], .cut 6 [4, 2150, 1120], .cut 34 [2117, 1088], .cut 6 [2052, 2150, 1120], .cut 34 [2117, 1088], .cut 8 [2117, 1088], .cut 77 [2117, 1088], .cut 8 [2117, 1088], .cut 55 [69, 1088], .cut 1 [2117, 1088, 1092], .cut 27 [2117, 1088], .cut 17 [1058], .cut 157 [2117, 1088], .cut 172 [2117, 1088], .cut 72 [2117, 1088], .cut 26 [2117, 1088], .cut 1 [2, 2150, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
