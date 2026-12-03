import RowSlice0259

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState156 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030300000c0c0, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 3472328295419265216, 1085102592520621068, 3689348813882969292, 3)

def group156_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState156)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group156_0 : verifiedNodes 0xffffffffcccccccc target 5 group156_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound156 : excluded 0xffffffffcccccccc target 6 nodeState156 :=
  joinSelected (ps := (group156_0States ++ [])) (codes := (readCodes 27 0x1c74971c74d71c769c1c769c8270c708708769c00092308728708708f087c660878760878070870e6)) (by decide) (by decide) (by decide +kernel) (verified_append group156_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group152_4States : List Position := (readCodes 1 0x753).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_4 : verifiedNodes 0xffffffffcccccccc target 6 group152_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088]] (by decide +kernel)

def nodeState157 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030300000c0c0, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 3472328295419265216, 1085102592520621068, 4557430887939886284, 3)

def group157_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState157)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group157_0 : verifiedNodes 0xffffffffcccccccc target 5 group157_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound157 : excluded 0xffffffffcccccccc target 6 nodeState157 :=
  joinSelected (ps := (group157_0States ++ [])) (codes := (readCodes 27 0x1c74971c74d71c769c1c769c8270c708708769c00092308728708708f087c660878760878070870e6)) (by decide) (by decide) (by decide +kernel) (verified_append group157_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group152_5States : List Position := (readCodes 2 0xb54754).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_5 : verifiedNodes 0xffffffffcccccccc target 6 group152_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2082, 166, 1120], .cut 116 [133, 1088]] (by decide +kernel)

def nodeState158 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1515151504044444, 0x333333330000cccc, 0x5555555544444444], 1519143629313295428, 4557430887939886284, 6148914690950186052, 0)

def group158_0States : List Position := (readCodes 2 0x241141).map (stepNumber 0xffffffffcccccccc nodeState158)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group158_0 : verifiedNodes 0xffffffffcccccccc target 5 group158_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 117 [133, 1088], .cut 2 [2052, 1093]] (by decide +kernel)

def nodeState159 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x15ff15ff04cc44cc, 0x333333330000cccc, 0x5555555544444444], 1585009778899043532, 71777214291247308, 1519143629313295428, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound159 : excluded 0xffffffffcccccccc target 5 nodeState159 :=
  joinSelected (ps := []) (codes := (readCodes 32 0x1c77a01c77a01c73c71c779879786c8237974980870870c74970870874974dc087087797ba7797ba77977979079073e6)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group158_1States : List Position := (readCodes 1 0x242).map (stepNumber 0xffffffffcccccccc nodeState158)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group158_1 : verifiedNodes 0xffffffffcccccccc target 5 group158_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2051, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound158 : excluded 0xffffffffcccccccc target 6 nodeState158 :=
  joinSelected (ps := (group158_0States ++ ([nodeState159] ++ (group158_1States ++ [])))) (codes := (readCodes 21 0x1c78238648238644970870874d8797000000797a7a000000a7a1e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group158_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState159] from ⟨nodeBound159, True.intro⟩) (verified_append group158_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group152_6States : List Position := (readCodes 2 0xa65965).map (stepNumber 0xffffffffcccccccc nodeState152)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group152_6 : verifiedNodes 0xffffffffcccccccc target 6 group152_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 1088], .cut 27 [133, 1088]] (by decide +kernel)

def nodeState160 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4040404040400000, 0x5555555544444444], 4629771061636890624, 4557430887939886284, 6148914690950186052, 3)

def group160_0States : List Position := (readCodes 4 0x251151250150).map (stepNumber 0xffffffffcccccccc nodeState160)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group160_0 : verifiedNodes 0xffffffffcccccccc target 5 group160_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 118 [133, 1088, 3207], .cut 34 [133, 1088], .cut 117 [133, 1088, 1094], .cut 2 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound160 : excluded 0xffffffffcccccccc target 6 nodeState160 :=
  joinSelected (ps := (group160_0States ++ [])) (codes := (readCodes 15 0x7a09274974dc7977974dca7a000000a7a907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group160_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound152 : excluded 0xffffffffcccccccc target 7 nodeState152 :=
  joinSelected (ps := (group152_0States ++ ([nodeState153] ++ (group152_1States ++ ([nodeState154] ++ (group152_2States ++ ([nodeState155] ++ (group152_3States ++ ([nodeState156] ++ (group152_4States ++ ([nodeState157] ++ (group152_5States ++ ([nodeState158] ++ (group152_6States ++ ([nodeState160] ++ []))))))))))))))) (codes := (readCodes 84 0x1c71c70007a07a00001c71c70007a07a08641c71c782369c69c8231c71c786469c69c00000092786669c69c0871c708708769c0878661c70c70000004970008238230870000877970007974dc0004dc4dc0004dc797000797000000000a7a000a7aa7a000a7a000000000000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group152_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState153] from ⟨nodeBound153, True.intro⟩) (verified_append group152_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState154] from ⟨nodeBound154, True.intro⟩) (verified_append group152_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState155] from ⟨nodeBound155, True.intro⟩) (verified_append group152_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState156] from ⟨nodeBound156, True.intro⟩) (verified_append group152_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState157] from ⟨nodeBound157, True.intro⟩) (verified_append group152_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState158] from ⟨nodeBound158, True.intro⟩) (verified_append group152_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState160] from ⟨nodeBound160, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))))))))

def nodeState161 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c0c0c0000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 868082074056916992, 1085102592520621068, 3689348813882969292, 2)

def group161_0States : List Position := (readCodes 13 0x432731a31631231931531131431730630530430).map (stepNumber 0xffffffffcccccccc nodeState161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_0 : verifiedNodes 0xffffffffcccccccc target 6 group161_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [69, 166, 1120], .cut 25 [1093, 166, 1120], .cut 6 [2117, 166, 1120], .cut 25 [3141, 166, 1120], .cut 6 [133, 1088], .cut 48 [1092, 166, 1120], .cut 48 [1092, 166, 1120], .cut 116 [133, 1088], .cut 6 [133, 1088], .cut 6 [133, 1088], .cut 6 [2082, 166, 1120], .cut 48 [3140, 166, 1120], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState162 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xcff0cff0ccc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 936481537087242444, 71777214291247308, 868082074056916992, 1)

def group162_0States : List Position := (readCodes 3 0x253231131).map (stepNumber 0xffffffffcccccccc nodeState162)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group162_0 : verifiedNodes 0xffffffffcccccccc target 5 group162_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 87 [1092, 166, 1120], .cut 6 [2148, 166, 1120], .cut 8 [133, 1088, 2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound162 : excluded 0xffffffffcccccccc target 6 nodeState162 :=
  joinSelected (ps := (group162_0States ++ [])) (codes := (readCodes 45 0x1c769c1c769c4980870870c74970870874971c73cf1c73cf823000823a2b08728f08728f1c73cf1c73cf4dc82b8234dc08728f08728f797a7a000000a7ab0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group162_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
