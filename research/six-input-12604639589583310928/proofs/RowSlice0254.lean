import RowSlice0253

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound115 : excluded 0xffffffffcccccccc target 6 nodeState115 :=
  joinSelected (ps := (group115_0States ++ [])) (codes := (readCodes 66 0x7a0c74a3a1d878f69c78f78fa3a78fc7469c69c8231c71c778fbb078f78f1c71c7823bb01d74d869c49882600049882669c69c4d80004d80000000874dc1c71c77973cf3c77971c71c74dc3cf1cf4a31c71c79079269079071c71c74a39264a3)) (by decide) (by decide) (by decide +kernel) (verified_append group115_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState116 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5555555544444444, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group116_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState116)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group116_0 : verifiedNodes 0xffffffffcccccccc target 5 group116_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2052, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound116 : excluded 0xffffffffcccccccc target 6 nodeState116 :=
  joinSelected (ps := (group116_0States ++ [])) (codes := (readCodes 28 0x69c0001c71d878f78fc6482478f78f86382378f78f8234d88668664d80874dc7977974dc4a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group116_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group105_6States : List Position := (readCodes 6 0xf52e52652d52c52452).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_6 : verifiedNodes 0xffffffffcccccccc target 6 group105_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2, 166, 1120], .cut 45 [133, 1088], .cut 27 [133, 1088, 3142], .cut 6 [2050, 166, 1120], .cut 45 [133, 1088], .cut 45 [133, 1088]] (by decide +kernel)

def nodeState117 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def nodeState118 : Position := ([0xcccccccc, 0xf0f0f0f0c0c0c0c, 0x11ff11ff00cc44cc, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 1296775004633711820, 71777214291247308, 1229782937960989764, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound118 : excluded 0xffffffffcccccccc target 5 nodeState118 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x69c1d81d8823c641c78231c71d74dc7977974dc1c73c71c74dc7877878237974d80870874d84d80870870c70970870874874dc0870876977979079076a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group117_0States : List Position := (readCodes 1 0x231).map (stepNumber 0xffffffffcccccccc nodeState117)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group117_0 : verifiedNodes 0xffffffffcccccccc target 5 group117_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088, 1094]] (by decide +kernel)

def nodeState119 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4444eeee44448888, 0x5555555544444444], 4919319400110393480, 1229782937960989764, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound119 : excluded 0xffffffffcccccccc target 5 nodeState119 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x69c69c1c71c729c29c1d71d71d81d878f78f0874974970874dc7977974dc9074a34a3907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound117 : excluded 0xffffffffcccccccc target 6 nodeState117 :=
  joinSelected (ps := ([nodeState118] ++ (group117_0States ++ ([nodeState119] ++ [])))) (codes := (readCodes 23 0x69c1d81d8864c64864bb01d70001c778f4970870874977970000007974a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState118] from ⟨nodeBound118, True.intro⟩) (verified_append group117_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState119] from ⟨nodeBound119, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def nodeState120 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc, 0x777777774444cccc], 8608480566872165580, 3689348813882969292, 6148914690950186052, 1)

def group120_0States : List Position := (readCodes 3 0x365065053).map (stepNumber 0xffffffffcccccccc nodeState120)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group120_0 : verifiedNodes 0xffffffffcccccccc target 5 group120_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [133, 1088, 1088], .cut 48 [133, 1088, 1088], .cut 48 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound120 : excluded 0xffffffffcccccccc target 6 nodeState120 :=
  joinSelected (ps := (group120_0States ++ [])) (codes := (readCodes 25 0xa7aa7a000bb0936864a7a78f78f0001c778f4d80870874d84dc7977974dc4f49079074f4)) (by decide) (by decide) (by decide +kernel) (verified_append group120_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group105_7States : List Position := (readCodes 1 0xe43).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_7 : verifiedNodes 0xffffffffcccccccc target 6 group105_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [133, 1088]] (by decide +kernel)

def nodeState121 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4444444444440000, 0x5555555544444444, 0x5555ffff4444cccc], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def group121_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState121)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group121_0 : verifiedNodes 0xffffffffcccccccc target 5 group121_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound121 : excluded 0xffffffffcccccccc target 6 nodeState121 :=
  joinSelected (ps := (group121_0States ++ [])) (codes := (readCodes 20 0x936000bb01d81d8864c6478f0874974970874dc7977974dc9074a34a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group121_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group105_8States : List Position := (readCodes 9 0xf54b54754f53e53653d53c53453).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_8 : verifiedNodes 0xffffffffcccccccc target 6 group105_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [133, 1088], .cut 48 [133, 1088, 1094], .cut 48 [133, 1088, 1094], .cut 48 [133, 1088], .cut 48 [133, 1088, 1094], .cut 45 [133, 1088], .cut 1 [2052, 166, 1120], .cut 15 [133, 1088], .cut 15 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound105 : excluded 0xffffffffcccccccc target 7 nodeState105 :=
  joinSelected (ps := (group105_0States ++ ([nodeState106] ++ (group105_1States ++ ([nodeState107] ++ (group105_2States ++ ([nodeState108] ++ (group105_3States ++ ([nodeState109] ++ (group105_4States ++ ([nodeState111] ++ ([nodeState112] ++ ([nodeState113] ++ (group105_5States ++ ([nodeState115] ++ ([nodeState116] ++ (group105_6States ++ ([nodeState117] ++ ([nodeState120] ++ (group105_7States ++ ([nodeState121] ++ (group105_8States ++ [])))))))))))))))))))))) (codes := (readCodes 164 0x69c000c74a7a1d800078f00078f00078fa7a78f000c74000c640008641c71c700078fbb078f00078f1c71c7000864bb01d70004d8a7a4d8000087000087000087a7a0870004d80004d80004d80004d80000871c70870000870000870004d81c70c700049782309700008778f08700008782308700049778f4870004dc0004dc000797a7a7970007970007970004dca7a4dc0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797823787000c7a78f787000c7a82382300079778f78f0007970870870004dc28f08f0004dc08708700079728f2870004f40004f4000907a7a9070009070009070004f4a7a4e4)) (by decide) (by decide) (by decide +kernel) (verified_append group105_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState106] from ⟨nodeBound106, True.intro⟩) (verified_append group105_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState107] from ⟨nodeBound107, True.intro⟩) (verified_append group105_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState108] from ⟨nodeBound108, True.intro⟩) (verified_append group105_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState109] from ⟨nodeBound109, True.intro⟩) (verified_append group105_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState111] from ⟨nodeBound111, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState112] from ⟨nodeBound112, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState113] from ⟨nodeBound113, True.intro⟩) (verified_append group105_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState115] from ⟨nodeBound115, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState116] from ⟨nodeBound116, True.intro⟩) (verified_append group105_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState117] from ⟨nodeBound117, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState120] from ⟨nodeBound120, True.intro⟩) (verified_append group105_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState121] from ⟨nodeBound121, True.intro⟩) (verified_append group105_8 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
