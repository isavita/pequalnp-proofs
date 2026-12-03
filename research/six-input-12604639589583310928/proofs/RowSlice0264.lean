import RowSlice0263

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound184 : excluded 0xffffffffcccccccc target 6 nodeState184 :=
  joinSelected (ps := ([nodeState185] ++ [])) (codes := (readCodes 18 0x69c0004d80870874d84dc7977974dc1d81d8864c640e4907907864)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState185] from ⟨nodeBound185, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group178_3States : List Position := (readCodes 2 0x765a65).map (stepNumber 0xffffffffcccccccc nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_3 : verifiedNodes 0xffffffffcccccccc target 6 group178_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [133, 1088], .cut 119 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound178 : excluded 0xffffffffcccccccc target 7 nodeState178 :=
  joinSelected (ps := (group178_0States ++ ([nodeState179] ++ ([nodeState180] ++ (group178_1States ++ ([nodeState181] ++ (group178_2States ++ ([nodeState182] ++ ([nodeState184] ++ (group178_3States ++ [])))))))))) (codes := (readCodes 63 0x86400086400069c69c0000008630000001c7000000823497000497087000087087000087497000497797000797000000000000000000797000797a7a000a7a000000000000000000a7a000a7a1e60001e69070009079070009071e60001e6)) (by decide) (by decide) (by decide +kernel) (verified_append group178_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState179] from ⟨nodeBound179, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState180] from ⟨nodeBound180, True.intro⟩) (verified_append group178_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState181] from ⟨nodeBound181, True.intro⟩) (verified_append group178_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState182] from ⟨nodeBound182, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState184] from ⟨nodeBound184, True.intro⟩) (verified_append group178_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def nodeState186 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x777777774444cccc], 8608480566872165580, 3689348813882969292, 6148914690950186052, 1)

def group186_0States : List Position := (readCodes 15 0x662562462b61761361661561861461061760660560460).map (stepNumber 0xffffffffcccccccc nodeState186)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group186_0 : verifiedNodes 0xffffffffcccccccc target 6 group186_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1088], .cut 66 [133, 1088, 1095], .cut 0 [1061], .cut 66 [133, 1088, 3143], .cut 36 [133, 1088], .cut 36 [133, 1088], .cut 2 [1060, 1056], .cut 48 [133, 1088, 1094], .cut 36 [133, 1088], .cut 48 [133, 1088, 3142], .cut 48 [133, 1088, 3142], .cut 121 [133, 1088], .cut 8 [133, 1088], .cut 106 [133, 1088], .cut 8 [133, 1088]] (by decide +kernel)

def nodeState187 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x770077004400cc00], 8574984533538032640, 71777214291247308, 8608480566872165580, 3)

def group187_0States : List Position := (readCodes 2 0x361061).map (stepNumber 0xffffffffcccccccc nodeState187)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group187_0 : verifiedNodes 0xffffffffcccccccc target 5 group187_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088], .cut 92 [133, 1088, 3142]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound187 : excluded 0xffffffffcccccccc target 6 nodeState187 :=
  joinSelected (ps := (group187_0States ++ [])) (codes := (readCodes 33 0x1c73cf3cf1c7823a2ba2b8231c78231c786308728f28f0874980870870c7497087087497797000a7aa7a000907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group187_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group186_1States : List Position := (readCodes 10 0xb65765b64764b54654763663563463).map (stepNumber 0xffffffffcccccccc nodeState186)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group186_1 : verifiedNodes 0xffffffffcccccccc target 6 group186_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1060], .cut 27 [133, 1088], .cut 46 [133, 1088], .cut 27 [133, 1088], .cut 84 [133, 1088], .cut 121 [133, 1088], .cut 5 [3073], .cut 121 [133, 1088], .cut 84 [133, 1088], .cut 84 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound186 : excluded 0xffffffffcccccccc target 7 nodeState186 :=
  joinSelected (ps := (group186_0States ++ ([nodeState187] ++ (group186_1States ++ [])))) (codes := (readCodes 60 0x69c0000008640001c71c78230008234d80004d80870000870870000874d80004d84dc0004dc7970007977970007974dc0004dc000000000a7a000a7aa7a000a7a0000000004f40004f49070009079070009074f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group186_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState187] from ⟨nodeBound187, True.intro⟩) (verified_append group186_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState188 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x333333330000cccc, 0x5555555544444444], 2459565875921979528, 3689348813882969292, 6148914690950186052, 2)

def group188_0States : List Position := (readCodes 13 0x442b41741341641541841441041740640540440).map (stepNumber 0xffffffffcccccccc nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_0 : verifiedNodes 0xffffffffcccccccc target 6 group188_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 66 [133, 1088, 2112], .cut 64 [1061, 166, 1120], .cut 15 [133, 1088], .cut 1 [2049, 166, 1120], .cut 48 [133, 1088, 2112], .cut 48 [133, 1088, 2112], .cut 48 [133, 1088, 2112], .cut 48 [133, 1088], .cut 2 [4, 1093], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 48 [133, 1088, 2112], .cut 81 [133, 1088]] (by decide +kernel)

def nodeState189 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x22ff22ff00cc88cc, 0x333333330000cccc, 0x5555555544444444], 2521772794976176332, 71777214291247308, 2459565875921979528, 1)

def group189_0States : List Position := (readCodes 2 0x341041).map (stepNumber 0xffffffffcccccccc nodeState189)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group189_0 : verifiedNodes 0xffffffffcccccccc target 5 group189_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 122 [133, 1088, 2112], .cut 1 [3172, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound189 : excluded 0xffffffffcccccccc target 6 nodeState189 :=
  joinSelected (ps := (group189_0States ++ [])) (codes := (readCodes 41 0x1c769c1c769c1c769c1c73cf823a2b823a2b4980870870c749708708749728f08708728f1c73c71c769c823a2b823a64797000a7aa7a000b0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group189_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group188_1States : List Position := (readCodes 10 0x964564b54754743643543443742642).map (stepNumber 0xffffffffcccccccc nodeState188)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group188_1 : verifiedNodes 0xffffffffcccccccc target 6 group188_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [133, 1088], .cut 107 [133, 1088], .cut 85 [133, 1088], .cut 27 [133, 1088], .cut 85 [133, 1088], .cut 27 [133, 1088], .cut 84 [133, 1088], .cut 5 [1], .cut 84 [133, 1088], .cut 121 [133, 1088]] (by decide +kernel)

def nodeState190 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x333333330000cccc, 0x4444444444440000], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def nodeState191 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x6666666644448888], 7378697628911175816, 2459565875921979528, 4919131752989196288, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound191 : excluded 0xffffffffcccccccc target 5 nodeState191 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x1c769c1c769c0870c74970871c71cf1c73c71c769c1c769c1c71e61c7907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound190 : excluded 0xffffffffcccccccc target 6 nodeState190 :=
  joinSelected (ps := ([nodeState191] ++ [])) (codes := (readCodes 18 0x82300008749749708749c797797798bb069cbb069c907bb069c907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState191] from ⟨nodeBound191, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState192 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x4444444444440000, 0x5555555544444444], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def nodeState193 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444, 0x6666666644448888], 7378697628911175816, 2459565875921979528, 4919131752989196288, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound193 : excluded 0xffffffffcccccccc target 5 nodeState193 :=
  joinSelected (ps := []) (codes := (readCodes 20 0x69c69c1c71c70874974970874dc7977974dc1d81d878f78f907d17b8f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
