import RowSlice0260

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group161_1States : List Position := (readCodes 12 0xb54754b63a63963863953553b43743732632).map (stepNumber 0xffffffffcccccccc nodeState161)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group161_1 : verifiedNodes 0xffffffffcccccccc target 6 group161_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088], .cut 38 [133, 1088], .cut 85 [133, 1088], .cut 6 [34, 166, 1120], .cut 116 [133, 1088], .cut 5 [1058], .cut 26 [133, 1088], .cut 47 [1060], .cut 46 [133, 1088], .cut 26 [133, 1088], .cut 85 [133, 1088], .cut 85 [133, 1088]] (by decide +kernel)

def nodeState163 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c0c0c0000, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x5555555544444444], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def group163_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group163_0 : verifiedNodes 0xffffffffcccccccc target 5 group163_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088, 2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound163 : excluded 0xffffffffcccccccc target 6 nodeState163 :=
  joinSelected (ps := (group163_0States ++ [])) (codes := (readCodes 18 0x1c786608708786682379700092779778f78f9271d8b8f907907d17)) (by decide) (by decide) (by decide +kernel) (verified_append group163_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState164 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c0c0c0000, 0xf0f0f0f0c0c0c0c, 0x4444444444440000, 0x5555555544444444], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def group164_0States : List Position := (readCodes 1 0x153).map (stepNumber 0xffffffffcccccccc nodeState164)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group164_0 : verifiedNodes 0xffffffffcccccccc target 5 group164_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound164 : excluded 0xffffffffcccccccc target 6 nodeState164 :=
  joinSelected (ps := (group164_0States ++ [])) (codes := (readCodes 21 0x69c0879278270878238230008644dc7977974dc1d8d2778f78f907d17b8f907)) (by decide) (by decide) (by decide +kernel) (verified_append group164_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound161 : excluded 0xffffffffcccccccc target 7 nodeState161 :=
  joinSelected (ps := (group161_0States ++ ([nodeState162] ++ (group161_1States ++ ([nodeState163] ++ ([nodeState164] ++ [])))))) (codes := (readCodes 81 0x1c71c792769c69c9271c71c700069c69c86669c69c0871c708708769c0878661c70c700000082700069c69c0001c71c700069c69c0001c71c70000008230000004977970007974dc0004dc4dc0004dc797000797a7a000a7a000000000000000000a7a000a7a9070009074b30004b34b30004b3907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group161_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState162] from ⟨nodeBound162, True.intro⟩) (verified_append group161_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState163] from ⟨nodeBound163, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState164] from ⟨nodeBound164, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState165 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x303030300000c0c0, 0x333333330000cccc, 0x5555555544444444], 3472328295419265216, 1085102592520621068, 3689348813882969292, 3)

def group165_0States : List Position := (readCodes 13 0x442741a41641241941541141441740640540440).map (stepNumber 0xffffffffcccccccc nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_0 : verifiedNodes 0xffffffffcccccccc target 6 group165_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [133, 1088, 3076], .cut 24 [133, 1088], .cut 6 [2181, 166, 1120], .cut 1 [2113, 166, 1120], .cut 48 [133, 1088, 3076], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 48 [133, 1088, 3076], .cut 2 [68, 1093], .cut 2 [68, 1093], .cut 14 [1060, 3075], .cut 48 [133, 1088], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState166 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff00ccc0cc, 0x333333330000cccc, 0x5555555544444444], 3530594504669970636, 71777214291247308, 3472328295419265216, 1)

def group166_0States : List Position := (readCodes 2 0xa31931).map (stepNumber 0xffffffffcccccccc nodeState166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group166_0 : verifiedNodes 0xffffffffcccccccc target 5 group166_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1124, 1093], .cut 4 [133, 1088, 3076, 1030]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound166 : excluded 0xffffffffcccccccc target 6 nodeState166 :=
  joinSelected (ps := (group166_0States ++ [])) (codes := (readCodes 96 0x8641c71c782369c69c8231c71c786469c69c4dc1c71c779769c7977971c71c74dc69c798797823797c7aa2b82bc7a823823797a2b7974d869c4980871c708708769c0874d81c70c7497823497087927087087823087497927497bab4dc4dc0877970870874dc087bab797287a7aba7ba7000797797000ba7ba7a7a7977976bb797797907ba79079077979076bbba7ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group166_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState167 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff00ccc0cc, 0x333333330000cccc, 0x5555555544444444], 3530594504669970636, 71777214291247308, 3472328295419265216, 1)

def group167_0States : List Position := (readCodes 2 0x241141).map (stepNumber 0xffffffffcccccccc nodeState167)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group167_0 : verifiedNodes 0xffffffffcccccccc target 5 group167_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1124, 166, 1120], .cut 4 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound167 : excluded 0xffffffffcccccccc target 6 nodeState167 :=
  joinSelected (ps := (group167_0States ++ [])) (codes := (readCodes 41 0x1c769c1c769c1c769c1c769c823a2b823a2b4980870870c7497087087497bab08708728f1c73c71c71cf823a2b823b27797a7a000000a7a6bb9079076bb)) (by decide) (by decide) (by decide +kernel) (verified_append group167_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState168 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f0f0c0c0c0c, 0x303030300000c0c0, 0x30ff30ff00ccc0cc, 0x333333330000cccc, 0x5555555544444444], 3530594504669970636, 71777214291247308, 3472328295419265216, 1)

def group168_0States : List Position := (readCodes 1 0x343).map (stepNumber 0xffffffffcccccccc nodeState168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group168_0 : verifiedNodes 0xffffffffcccccccc target 5 group168_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound168 : excluded 0xffffffffcccccccc target 6 nodeState168 :=
  joinSelected (ps := (group168_0States ++ [])) (codes := (readCodes 38 0x1c769c1c769c1c77971c779879782b8237971c769c1c769c9270004981c74971c78278234974dc497497697087ba7797ba7797797907907ba7)) (by decide) (by decide) (by decide +kernel) (verified_append group168_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group165_1States : List Position := (readCodes 2 0x642242).map (stepNumber 0xffffffffcccccccc nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_1 : verifiedNodes 0xffffffffcccccccc target 6 group165_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState169 : Position := ([0xcccccccc, 0xffff0000cccc, 0xcf00cf00cc000c, 0xf0f0f0f0c0c0c0c, 0x303030300000c0c0, 0x333333330000cccc, 0x5555555544444444], 58266209250705420, 71777214291247308, 3472328295419265216, 2)

def group169_0States : List Position := (readCodes 2 0x354142).map (stepNumber 0xffffffffcccccccc nodeState169)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group169_0 : verifiedNodes 0xffffffffcccccccc target 5 group169_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1124, 1093], .cut 85 [133, 1088, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound169 : excluded 0xffffffffcccccccc target 6 nodeState169 :=
  joinSelected (ps := (group169_0States ++ [])) (codes := (readCodes 38 0x1c769c1c769c1c769c1c769c0004981c74971c782782349728749c1c77971c779782b8237970004974dc497697ba7797ba7797907f97797907)) (by decide) (by decide) (by decide +kernel) (verified_append group169_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group165_2States : List Position := (readCodes 2 0x543742).map (stepNumber 0xffffffffcccccccc nodeState165)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group165_2 : verifiedNodes 0xffffffffcccccccc target 6 group165_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [133, 1088], .cut 5 [1058]] (by decide +kernel)

def nodeState170 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030300000c0c0, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 4557430887939886284, 1085102592520621068, 3472328295419265216, 1)

def group170_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState170)

end Rowsffffffffcccccccch11

end SixInput128114
