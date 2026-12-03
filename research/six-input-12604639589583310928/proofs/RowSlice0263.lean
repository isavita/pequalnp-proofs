import RowSlice0262

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState177 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4040404040400000, 0x5555555544444444], 4629771061636890624, 3689348813882969292, 5787213826776645696, 3)

def group177_0States : List Position := (readCodes 4 0x251151250150).map (stepNumber 0xffffffffcccccccc nodeState177)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group177_0 : verifiedNodes 0xffffffffcccccccc target 5 group177_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 118 [133, 1088, 3207], .cut 34 [133, 1088], .cut 117 [133, 1088, 1094], .cut 2 [1060]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound177 : excluded 0xffffffffcccccccc target 6 nodeState177 :=
  joinSelected (ps := (group177_0States ++ [])) (codes := (readCodes 19 0x7a01c769c1c769c9274974dc7977974dca7a000000a7a907000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group177_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group172_3States : List Position := (readCodes 2 0xb65765).map (stepNumber 0xffffffffcccccccc nodeState172)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group172_3 : verifiedNodes 0xffffffffcccccccc target 6 group172_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1088], .cut 1 [2, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound172 : excluded 0xffffffffcccccccc target 7 nodeState172 :=
  joinSelected (ps := (group172_0States ++ ([nodeState173] ++ (group172_1States ++ ([nodeState174] ++ (group172_2States ++ ([nodeState175] ++ ([nodeState176] ++ ([nodeState177] ++ (group172_3States ++ [])))))))))) (codes := (readCodes 66 0x1c7864e3a82482369c69c823e3a82386469c69c8230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dca7a000a7a000000000000000000a7a000a7a1e60001e69070009079070009071e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group172_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState173] from ⟨nodeBound173, True.intro⟩) (verified_append group172_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState174] from ⟨nodeBound174, True.intro⟩) (verified_append group172_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState175] from ⟨nodeBound175, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState176] from ⟨nodeBound176, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState177] from ⟨nodeBound177, True.intro⟩) (verified_append group172_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def nodeState178 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x5555555544444444], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def group178_0States : List Position := (readCodes 13 0x442741a41641241941541141441740640540440).map (stepNumber 0xffffffffcccccccc nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_0 : verifiedNodes 0xffffffffcccccccc target 6 group178_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [133, 1088, 64], .cut 64 [133, 1088], .cut 33 [133, 1088], .cut 1 [1, 166, 1120], .cut 48 [133, 1088, 64], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 48 [133, 1088, 64], .cut 2 [2052, 1093], .cut 2 [2052, 1093], .cut 113 [1], .cut 48 [133, 1088], .cut 41 [133, 1088]] (by decide +kernel)

def nodeState179 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x11ff11ff00cc44cc, 0x333333330000cccc, 0x5555555544444444], 1296775004633711820, 71777214291247308, 1229782937960989764, 1)

def group179_0States : List Position := (readCodes 2 0xa31931).map (stepNumber 0xffffffffcccccccc nodeState179)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group179_0 : verifiedNodes 0xffffffffcccccccc target 5 group179_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [133, 1088], .cut 4 [133, 1088, 64, 1030]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound179 : excluded 0xffffffffcccccccc target 6 nodeState179 :=
  joinSelected (ps := (group179_0States ++ [])) (codes := (readCodes 96 0x8641c71c782369c69c8231c71c786469c69c4dc1c71c779769c3c77971c71c74dc69c798797823797c7aa6c82bc7a823823797a6c7974d869c4980871c708708769c0874d81c70c7497823497087927087087823087497927497bab4dc4dc0877970870874dc087bab797697a7aba7ba7000797797000ba7ba7a7a7977973ee797797907ba79079077979073eeba73e6)) (by decide) (by decide) (by decide +kernel) (verified_append group179_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState180 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x11ff11ff00cc44cc, 0x333333330000cccc, 0x5555555544444444], 1296775004633711820, 71777214291247308, 1229782937960989764, 1)

def group180_0States : List Position := (readCodes 2 0x241141).map (stepNumber 0xffffffffcccccccc nodeState180)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group180_0 : verifiedNodes 0xffffffffcccccccc target 5 group180_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1124, 166, 1120], .cut 4 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound180 : excluded 0xffffffffcccccccc target 6 nodeState180 :=
  joinSelected (ps := (group180_0States ++ [])) (codes := (readCodes 41 0x1c769c1c769c1c73cf1c769c823a2b823a6c4980870870c7497087087497bab087087bab1c769c1c71cf823a6c823a23797a7a000000a7a3ee9079073ee)) (by decide) (by decide) (by decide +kernel) (verified_append group180_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group178_1States : List Position := (readCodes 6 0x443742a42642242942).map (stepNumber 0xffffffffcccccccc nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_1 : verifiedNodes 0xffffffffcccccccc target 6 group178_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 119 [133, 1088], .cut 41 [133, 1088], .cut 41 [133, 1088], .cut 119 [133, 1088], .cut 90 [133, 1088], .cut 85 [133, 1088]] (by decide +kernel)

def nodeState181 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1f1f1f1f0c0c4c4c, 0x333333330000cccc, 0x5555555544444444], 2242545357660376140, 1085102592520621068, 1229782937960989764, 1)

def group181_0States : List Position := (readCodes 3 0x54341041).map (stepNumber 0xffffffffcccccccc nodeState181)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group181_0 : verifiedNodes 0xffffffffcccccccc target 5 group181_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088, 64], .cut 48 [3140, 166, 1120], .cut 85 [133, 1088, 64]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound181 : excluded 0xffffffffcccccccc target 6 nodeState181 :=
  joinSelected (ps := (group181_0States ++ [])) (codes := (readCodes 33 0x82469c82369c1c71c769c7a082392782300069c0870870c78230870879234977974dc4dc797000a7aa7a0001e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group181_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group178_2States : List Position := (readCodes 6 0xb64764b54754743643).map (stepNumber 0xffffffffcccccccc nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_2 : verifiedNodes 0xffffffffcccccccc target 6 group178_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 85 [133, 1088], .cut 119 [133, 1088], .cut 84 [133, 1088], .cut 84 [133, 1088], .cut 119 [133, 1088], .cut 5 [3073]] (by decide +kernel)

def nodeState182 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x777777774444cccc], 8608480566872165580, 3689348813882969292, 6148914690950186052, 1)

def nodeState183 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x6666666644448888], 7378697628911175816, 1229782937960989764, 8608480566872165580, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound183 : excluded 0xffffffffcccccccc target 5 nodeState183 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c769c1c769c0870c74970871c71cf1c73c71c769c1c769c1c71e61c7907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound182 : excluded 0xffffffffcccccccc target 6 nodeState182 :=
  joinSelected (ps := ([nodeState183] ++ [])) (codes := (readCodes 18 0x8640004980870874d749c797797798bb069cbb069c69c907907fa0)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState183] from ⟨nodeBound183, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState184 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x5555555544444444, 0x777777774444cccc], 8608480566872165580, 3689348813882969292, 6148914690950186052, 1)

def nodeState185 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x6666666644448888], 7378697628911175816, 1229782937960989764, 8608480566872165580, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound185 : excluded 0xffffffffcccccccc target 5 nodeState185 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x69c69c1c71c70874974970874dc7977974dc1d81d878f78f907d17b8f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
