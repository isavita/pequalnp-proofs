import RowSlice0250

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState93 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444], 4557430887939886284, 1085102592520621068, 3689348813882969292, 1)

def group93_0States : List Position := (readCodes 6 0x352052251151350050).map (stepNumber 0xffffffffcccccccc nodeState93)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group93_0 : verifiedNodes 0xffffffffcccccccc target 5 group93_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1157, 1121], .cut 24 [1124, 166, 1120, 3240], .cut 55 [1124, 166, 1120], .cut 8 [1124, 166, 1120], .cut 39 [1124, 1093], .cut 86 [133, 1088, 3206]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound93 : excluded 0xffffffffcccccccc target 6 nodeState93 :=
  joinSelected (ps := (group93_0States ++ [])) (codes := (readCodes 28 0x1c77a01c77a01c769c1c769c1d869c0870870c7497823087000a7aa7a000ba7000000ba7000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group93_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState94 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xc0c0c0c0c0c0000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 868082074056916992, 1085102592520621068, 3689348813882969292, 2)

def nodeState95 : Position := ([0xcccccccc, 0xffffff00cccccc, 0xcff0cff0ccc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 936481537087242444, 71777214291247308, 868082074056916992, 1)

def group95_0States : List Position := (readCodes 1 0x242).map (stepNumber 0xffffffffcccccccc nodeState95)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group95_0 : verifiedNodes 0xffffffffcccccccc target 4 group95_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1120, 2053]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound95 : excluded 0xffffffffcccccccc target 5 nodeState95 :=
  joinSelected (ps := (group95_0States ++ [])) (codes := (readCodes 44 0x1c769c1c71d74980870870c70970870874871c73c71c71cf1d80001d83d808708f0872871c749c1c74dc78f78f1d84dc0874dc0876977977974dca7ab0790790790f)) (by decide) (by decide) (by decide +kernel) (verified_append group95_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

def group94_0States : List Position := (readCodes 3 0x232132231).map (stepNumber 0xffffffffcccccccc nodeState94)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group94_0 : verifiedNodes 0xffffffffcccccccc target 5 group94_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1120], .cut 87 [1092, 166, 1120], .cut 88 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound94 : excluded 0xffffffffcccccccc target 6 nodeState94 :=
  joinSelected (ps := ([nodeState95] ++ (group94_0States ++ []))) (codes := (readCodes 27 0x1c769c1c71d769c0870870c709769c1c769c1c7823497a7a000000a7aba7000000ba79074a34a3907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState95] from ⟨nodeBound95, True.intro⟩) (verified_append group94_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def nodeState96 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x303030300000c0c0, 0x333333330000cccc, 0x5555555544444444], 3472328295419265216, 1085102592520621068, 3689348813882969292, 3)

def group96_0States : List Position := (readCodes 4 0x242142241141).map (stepNumber 0xffffffffcccccccc nodeState96)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group96_0 : verifiedNodes 0xffffffffcccccccc target 5 group96_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 70 [1124, 1093], .cut 8 [1124, 166, 1120], .cut 1 [1124, 166, 1120], .cut 70 [3172, 1093]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound96 : excluded 0xffffffffcccccccc target 6 nodeState96 :=
  joinSelected (ps := (group96_0States ++ [])) (codes := (readCodes 26 0x1c769c1c769c1c769c1c769c1d84981c74971c7087a7a000000a7aba7000000ba74a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group96_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group85_4States : List Position := (readCodes 3 0xe53d53c53).map (stepNumber 0xffffffffcccccccc nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_4 : verifiedNodes 0xffffffffcccccccc target 6 group85_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1124, 166, 1120], .cut 27 [1124, 166, 1120], .cut 89 [133, 1088]] (by decide +kernel)

def nodeState97 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group97_0States : List Position := (readCodes 3 0x152351051).map (stepNumber 0xffffffffcccccccc nodeState97)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group97_0 : verifiedNodes 0xffffffffcccccccc target 5 group97_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1120], .cut 42 [133, 1088, 2181], .cut 34 [133, 1088, 1190]] (by decide +kernel)

def nodeState98 : Position := ([0xcccccccc, 0xafafaf008c8c8c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 49451287087713420, 72057589756382412, 5787213826776645696, 2)

def group98_0States : List Position := (readCodes 1 0x121).map (stepNumber 0xffffffffcccccccc nodeState98)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group98_0 : verifiedNodes 0xffffffffcccccccc target 4 group98_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound98 : excluded 0xffffffffcccccccc target 5 nodeState98 :=
  joinSelected (ps := (group98_0States ++ [])) (codes := (readCodes 32 0x1d878f78f1d849849869c4d80d878f68f68fa3a69c1c71c71d878f1d878f0870874d8bbb4dc7970007979074a34a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group98_0 (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound97 : excluded 0xffffffffcccccccc target 6 nodeState97 :=
  joinSelected (ps := (group97_0States ++ ([nodeState98] ++ []))) (codes := (readCodes 22 0x1c71d869c8231d81d89279271d8087a7a000000a7a000ba7ba70004a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group97_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState98] from ⟨nodeBound98, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def nodeState99 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x1111111100004444, 0x333333330000cccc, 0x5555555544444444], 1229782937960989764, 3689348813882969292, 6148914690950186052, 0)

def group99_0States : List Position := (readCodes 3 0x142241141).map (stepNumber 0xffffffffcccccccc nodeState99)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group99_0 : verifiedNodes 0xffffffffcccccccc target 5 group99_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 90 [133, 1088], .cut 41 [1124, 166, 1120], .cut 1 [1124, 166, 1120]] (by decide +kernel)

def nodeState100 : Position := ([0xcccccccc, 0xeeeeee00cc8888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444], 67253750440167560, 72057589756382412, 1229782937960989764, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound100 : excluded 0xffffffffcccccccc target 5 nodeState100 :=
  joinSelected (ps := []) (codes := (readCodes 32 0x1d878f78f1d74980870874d749708708768fbb069c1c71c71d878f1d878f497087497087797797ba7a7a9074a34a3907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound99 : excluded 0xffffffffcccccccc target 6 nodeState99 :=
  joinSelected (ps := (group99_0States ++ ([nodeState100] ++ []))) (codes := (readCodes 21 0x1d869c1d71c7823497087087497a7a000000a7aba7000000ba74a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append group99_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState100] from ⟨nodeBound100, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def nodeState101 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x777777774444cccc], 8608480566872165580, 3689348813882969292, 6148914690950186052, 1)

def group101_0States : List Position := (readCodes 4 0x362062361061).map (stepNumber 0xffffffffcccccccc nodeState101)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group101_0 : verifiedNodes 0xffffffffcccccccc target 5 group101_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124, 166, 1120], .cut 42 [133, 1088], .cut 91 [133, 1088], .cut 92 [133, 1088, 3142]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound101 : excluded 0xffffffffcccccccc target 6 nodeState101 :=
  joinSelected (ps := (group101_0States ++ [])) (codes := (readCodes 20 0x69c1d81c78234d80870874d8000a7aa7a000000ba7ba70004e49079074e4)) (by decide) (by decide) (by decide +kernel) (verified_append group101_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState102 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x2222222200008888, 0x333333330000cccc, 0x5555555544444444], 2459565875921979528, 3689348813882969292, 6148914690950186052, 2)

end Rowsffffffffcccccccch11

end SixInput128114
