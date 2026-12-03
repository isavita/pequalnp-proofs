import RowSlice0365

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group757_3States : List Position := (readCodes 16 0x753e53653d53553c53453f43e43d43c43d52952552f51751).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_3 : verifiedNodes 0xffffffffcccccccc target 7 group757_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1061], .cut 34 [1061, 2177], .cut 1 [1061, 1060], .cut 106 [1061], .cut 80 [1060], .cut 29 [3075], .cut 135 [1061], .cut 29 [3075], .cut 29 [3075], .cut 26 [1061], .cut 26 [1061, 3108], .cut 58 [1061], .cut 58 [1061], .cut 26 [1061], .cut 171 [1060], .cut 55 [1061]] (by decide +kernel)

def nodeState762 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5000500040004000, 0x5500550044004400, 0x5555555544444444], 5764695485038215168, 1085102592520621068, 6124988952853103616, 3)

def group762_0States : List Position := (readCodes 2 0x154152).map (stepNumber 0xffffffffcccccccc nodeState762)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group762_0 : verifiedNodes 0xffffffffcccccccc target 6 group762_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1061], .cut 9 [3, 1094]] (by decide +kernel)

def nodeState763 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x233323338ccc8ccc, 0x5500550044004400, 0x5555555544444444], 2536409719452241100, 3689348817318890700, 5764695485038215168, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound763 : excluded 0xffffffffcccccccc target 6 nodeState763 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x69c1c78231c7863823a2ba2b82328f0870879238234dc4dca6478f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group762_1States : List Position := (readCodes 2 0x375365).map (stepNumber 0xffffffffcccccccc nodeState762)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group762_1 : verifiedNodes 0xffffffffcccccccc target 6 group762_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2, 1094], .cut 41 [2, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound762 : excluded 0xffffffffcccccccc target 7 nodeState762 :=
  joinSelected (ps := (group762_0States ++ ([nodeState763] ++ (group762_1States ++ [])))) (codes := (readCodes 29 0x69c0000001c78231c7863823a2ba2b8238230000008234980870870c728f0001d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group762_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState763] from ⟨nodeBound763, True.intro⟩) (verified_append group762_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group757_4States : List Position := (readCodes 4 0xe63d63563c63).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_4 : verifiedNodes 0xffffffffcccccccc target 7 group757_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1061, 3108], .cut 27 [1061, 1060], .cut 27 [1061, 1060], .cut 106 [1061]] (by decide +kernel)

def nodeState764 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group764_0States : List Position := (readCodes 15 0x765a65965565165664464654454953553a52652952452).map (stepNumber 0xffffffffcccccccc nodeState764)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group764_0 : verifiedNodes 0xffffffffcccccccc target 6 group764_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 3108], .cut 77 [1061, 1059], .cut 8 [1061, 3108], .cut 41 [1061, 3107], .cut 1 [1061, 3108, 1092], .cut 27 [1061, 1060], .cut 29 [3074, 3108], .cut 29 [3074, 3108], .cut 29 [3075, 3107], .cut 29 [3075, 3107], .cut 8 [1061, 3108], .cut 41 [1061, 3107], .cut 8 [1061, 3108], .cut 8 [1061, 3108], .cut 26 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound764 : excluded 0xffffffffcccccccc target 7 nodeState764 :=
  joinSelected (ps := (group764_0States ++ [])) (codes := (readCodes 75 0x1c70001c700069c3cf0000000001c769c1c782369c69ca2b000a2ba2b69c69c8230008238231c71c79270009279271c71c782300082300000008749c1c71c70000003c70001c71c749c00049c1d81c71c778fd3678f78f1c71c71d8d361d71e61c71c79079269079071c71c71e6926d18)) (by decide) (by decide) (by decide +kernel) (verified_append group764_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState765 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5500550044004400, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group765_0States : List Position := (readCodes 6 0x365265165065252152).map (stepNumber 0xffffffffcccccccc nodeState765)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group765_0 : verifiedNodes 0xffffffffcccccccc target 6 group765_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [1061], .cut 8 [1061, 3108], .cut 8 [1061, 3107], .cut 8 [1061, 3108], .cut 8 [1061], .cut 41 [2, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound765 : excluded 0xffffffffcccccccc target 7 nodeState765 :=
  joinSelected (ps := (group765_0States ++ [])) (codes := (readCodes 31 0x69c1c7000000000000824823823863823a2ba2b8238239279278230874dc0000004dc1d878f78f1d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group765_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group757_5States : List Position := (readCodes 17 0xf65b65765f64e64664d64c64464f54754e54654d54554c54454).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_5 : verifiedNodes 0xffffffffcccccccc target 7 group757_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [3075], .cut 29 [3075], .cut 9 [1061], .cut 182 [1061], .cut 29 [3075], .cut 29 [3075], .cut 9 [1061], .cut 9 [1061, 36], .cut 29 [3075], .cut 29 [3075], .cut 36 [1061, 1153], .cut 29 [3075], .cut 29 [3075], .cut 154 [1061], .cut 41 [1061], .cut 1 [3, 1094], .cut 41 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound757 : excluded 0xffffffffcccccccc target 8 nodeState757 :=
  joinSelected (ps := (group757_0States ++ ([nodeState758] ++ (group757_1States ++ ([nodeState760] ++ (group757_2States ++ ([nodeState761] ++ (group757_3States ++ ([nodeState762] ++ (group757_4States ++ ([nodeState764] ++ ([nodeState765] ++ (group757_5States ++ []))))))))))))) (codes := (readCodes 120 0x3cf0008641c71c70008230008230008231c71c7000864000863000823000823000a2b000a2b000a2b000a2b0008230008230004d80004980000871c70870000870000870004d81c70c700008700008700028f00028f00028f00028f000087000087000bab823823000087927087000087823087000bab9279230000000007970001d80001d800078f00078f00078f00078f0001d80001d8000907000907000b0f000b0f000b0f000b0f000907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group757_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState758] from ⟨nodeBound758, True.intro⟩) (verified_append group757_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState760] from ⟨nodeBound760, True.intro⟩) (verified_append group757_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState761] from ⟨nodeBound761, True.intro⟩) (verified_append group757_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState762] from ⟨nodeBound762, True.intro⟩) (verified_append group757_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState764] from ⟨nodeBound764, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState765] from ⟨nodeBound765, True.intro⟩) (verified_append group757_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))

def group689_8States : List Position := (readCodes 6 0xd53c53f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_8 : verifiedNodes 0xffffffffcccccccc target 8 group689_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 29 [], .cut 29 [], .cut 29 [], .cut 29 [], .cut 26 [1061], .cut 27 [1061]] (by decide +kernel)

def nodeState766 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group766_0States : List Position := (readCodes 25 0x632d32532c32432f31731e31631d31531c31431f30730e30a30630230d30930530130c30430).map (stepNumber 0xffffffffcccccccc nodeState766)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group766_0 : verifiedNodes 0xffffffffcccccccc target 7 group766_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 12 [2050, 1094], .cut 36 [1061], .cut 36 [1061], .cut 46 [1061], .cut 46 [1061], .cut 12 [1061], .cut 12 [1061], .cut 46 [1061], .cut 46 [1061], .cut 36 [1061], .cut 36 [64, 1094], .cut 6 [1061], .cut 6 [2050, 1094], .cut 170 [1061], .cut 46 [1061], .cut 6 [1061], .cut 6 [2050, 1094], .cut 6 [2050, 1094], .cut 6 [2050, 1094], .cut 56 [1061], .cut 56 [2050, 1094], .cut 171 [1060], .cut 46 [1061], .cut 56 [1061]] (by decide +kernel)

def group766_1States : List Position := (readCodes 24 0xf65e65d65c65f64b64764d63963563f53b53e53a53d53953c53853f43b43743f32732e32).map (stepNumber 0xffffffffcccccccc nodeState766)

end Rowsffffffffcccccccch11

end SixInput128114
