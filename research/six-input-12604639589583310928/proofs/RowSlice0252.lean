import RowSlice0251

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group102_0States : List Position := (readCodes 4 0x342042241141).map (stepNumber 0xffffffffcccccccc nodeState102)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group102_0 : verifiedNodes 0xffffffffcccccccc target 5 group102_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 42 [133, 1088], .cut 81 [1124, 166, 1120], .cut 1 [133, 1088, 2112], .cut 1 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound102 : excluded 0xffffffffcccccccc target 6 nodeState102 :=
  joinSelected (ps := (group102_0States ++ [])) (codes := (readCodes 19 0x8241c71d8087866866087000a7aa7a000ba7000000ba79071e61e6907)) (by decide) (by decide) (by decide +kernel) (verified_append group102_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState103 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4444444444440000, 0x5555555544444444], 4919131752989196288, 3689348813882969292, 6148914690950186052, 3)

def group103_0States : List Position := (readCodes 1 0x51).map (stepNumber 0xffffffffcccccccc nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_0 : verifiedNodes 0xffffffffcccccccc target 5 group103_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1120]] (by decide +kernel)

def nodeState104 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x4400440044000000, 0x5555555544444444], 4899991162510639104, 71777214291247308, 4919131752989196288, 3)

def group104_0States : List Position := (readCodes 1 0x241).map (stepNumber 0xffffffffcccccccc nodeState104)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group104_0 : verifiedNodes 0xffffffffcccccccc target 4 group104_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [2179, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound104 : excluded 0xffffffffcccccccc target 5 nodeState104 :=
  joinSelected (ps := (group104_0States ++ [])) (codes := (readCodes 38 0x69c1c78231c71d782b4980870870c7087ba7ba30870970870874871c749c1c74dc4dc0007977971d80dc1d84dc0874dc087bbb907ba7b97907)) (by decide) (by decide) (by decide +kernel) (verified_append group104_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group103_1States : List Position := (readCodes 2 0x252152).map (stepNumber 0xffffffffcccccccc nodeState103)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group103_1 : verifiedNodes 0xffffffffcccccccc target 5 group103_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 93 [133, 1088, 1094], .cut 94 [1124, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound103 : excluded 0xffffffffcccccccc target 6 nodeState103 :=
  joinSelected (ps := (group103_0States ++ ([nodeState104] ++ (group103_1States ++ [])))) (codes := (readCodes 18 0x69c823087497497087a7a000000a7a000ba7ba70009074a34a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group103_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState104] from ⟨nodeBound104, True.intro⟩) (verified_append group103_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound85 : excluded 0xffffffffcccccccc target 7 nodeState85 :=
  joinSelected (ps := (group85_0States ++ ([nodeState86] ++ (group85_1States ++ ([nodeState88] ++ (group85_2States ++ ([nodeState92] ++ (group85_3States ++ ([nodeState93] ++ ([nodeState94] ++ ([nodeState96] ++ (group85_4States ++ ([nodeState97] ++ ([nodeState99] ++ ([nodeState101] ++ ([nodeState102] ++ ([nodeState103] ++ []))))))))))))))))) (codes := (readCodes 164 0x1d81c71c700082369c69c0008231c71c70001d869c1d70004d869c4980000871c708700008769c0870004d81c70c70004978230970000871d80870000878230870004971d8487000a7a1c71c700000069c69c0000001c71c7000a7a69c69c0000001d878f000a7ae3b78f000a7a1d81d8000000e3be2b000000087087000a7afbbfab000a7a087087000000fbbbbb0000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba71d81d8000000a2b82b0000001d81d8000ba7a2b3d8000ba708708700000028f08f000000087087000ba728f2870000000007970006bb000f0f000907a7a9070009070009070006bba7a6ab)) (by decide) (by decide) (by decide +kernel) (verified_append group85_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState86] from ⟨nodeBound86, True.intro⟩) (verified_append group85_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState88] from ⟨nodeBound88, True.intro⟩) (verified_append group85_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState92] from ⟨nodeBound92, True.intro⟩) (verified_append group85_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState93] from ⟨nodeBound93, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState94] from ⟨nodeBound94, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState96] from ⟨nodeBound96, True.intro⟩) (verified_append group85_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState97] from ⟨nodeBound97, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState99] from ⟨nodeBound99, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState101] from ⟨nodeBound101, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState102] from ⟨nodeBound102, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState103] from ⟨nodeBound103, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))))))))))

def group74_3States : List Position := (readCodes 17 0xc51f41b41e41d41c41841f31b31e31d31c31831f21e21a21d21).map (stepNumber 0xffffffffcccccccc nodeState74)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group74_3 : verifiedNodes 0xffffffffcccccccc target 7 group74_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [1060], .cut 3 [133, 1088], .cut 3 [133, 1088], .cut 3 [133, 1088], .cut 6 [133, 1088], .cut 6 [133, 1088], .cut 13 [133, 1088], .cut 6 [133, 1088], .cut 6 [133, 1088], .cut 6 [133, 1088], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 2 [1060], .cut 48 [133, 1088], .cut 48 [133, 1088], .cut 33 [133, 1088]] (by decide +kernel)

def nodeState105 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group105_0States : List Position := (readCodes 7 0xc21f50750e50d50550c50).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_0 : verifiedNodes 0xffffffffcccccccc target 6 group105_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1088], .cut 36 [133, 1088], .cut 36 [133, 1088, 2242], .cut 0 [1061, 1061], .cut 36 [133, 1088], .cut 74 [1060, 1061], .cut 50 [133, 1088, 1094]] (by decide +kernel)

def nodeState106 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group106_0States : List Position := (readCodes 3 0x263063161).map (stepNumber 0xffffffffcccccccc nodeState106)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group106_0 : verifiedNodes 0xffffffffcccccccc target 5 group106_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [1091, 166, 1120], .cut 38 [133, 1088], .cut 27 [3076, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound106 : excluded 0xffffffffcccccccc target 6 nodeState106 :=
  joinSelected (ps := (group106_0States ++ [])) (codes := (readCodes 53 0x69c1d878f78fc641c778f1c71d7a7a000a7a0001c73cf1c73cf82378f82378f4d80870874d84d80870870c709708708748728f4dc87a0004dc1c73cf1c73cf4dc78f82378f7970874dcb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group106_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group105_1States : List Position := (readCodes 3 0xc31f21e21).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_1 : verifiedNodes 0xffffffffcccccccc target 6 group105_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088, 1094], .cut 95 [133, 1088], .cut 81 [133, 1088, 1094]] (by decide +kernel)

def nodeState107 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x33ff33ff00cccccc, 0x5555555544444444, 0x5555ffff4444cccc], 3746770585318640844, 71777214291247308, 3689348813882969292, 1)

def group107_0States : List Position := (readCodes 3 0x264064161).map (stepNumber 0xffffffffcccccccc nodeState107)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group107_0 : verifiedNodes 0xffffffffcccccccc target 5 group107_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133, 1088, 1029], .cut 93 [133, 1088, 1029], .cut 93 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound107 : excluded 0xffffffffcccccccc target 6 nodeState107 :=
  joinSelected (ps := (group107_0States ++ [])) (codes := (readCodes 49 0x69ca7a000a7a0001c7bb01c7bb01d81d8823c641c78231c71d778f4d80870874d84d80870870c7bab087087bab09708708748787a87a000a7a1c73c71c71cf797823c7a6ab9079076ab)) (by decide) (by decide) (by decide +kernel) (verified_append group107_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
