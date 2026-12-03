import RowSlice0252

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group105_2States : List Position := (readCodes 1 0xe31).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_2 : verifiedNodes 0xffffffffcccccccc target 6 group105_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088, 1094]] (by decide +kernel)

def nodeState108 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x330033000000cc00, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 3674993371027393536, 71777214291247308, 3689348813882969292, 3)

def group108_0States : List Position := (readCodes 2 0x263063).map (stepNumber 0xffffffffcccccccc nodeState108)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group108_0 : verifiedNodes 0xffffffffcccccccc target 5 group108_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088, 3077], .cut 1 [133, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound108 : excluded 0xffffffffcccccccc target 6 nodeState108 :=
  joinSelected (ps := (group108_0States ++ [])) (codes := (readCodes 47 0x69c1d81d8823c641c78231c71d7a7a000a7a0003cf1c73cf1c778f4d80870874d84d80870870c709708708748708728f28f0874dc7977974dc1c73cf1c73cfc7a907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (verified_append group108_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group105_3States : List Position := (readCodes 8 0xe51d51551c51f41e41d41c41).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_3 : verifiedNodes 0xffffffffcccccccc target 6 group105_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [133, 1088, 1094], .cut 96 [133, 1088], .cut 56 [133, 1088, 1094], .cut 97 [133, 1088], .cut 98 [133, 1088, 1094], .cut 45 [133, 1088], .cut 45 [133, 1088], .cut 56 [133, 1088, 1094]] (by decide +kernel)

def nodeState109 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group109_0States : List Position := (readCodes 7 0x552642442941541740540).map (stepNumber 0xffffffffcccccccc nodeState109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group109_0 : verifiedNodes 0xffffffffcccccccc target 5 group109_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 1088, 3239], .cut 36 [133, 1088, 1191], .cut 56 [133, 1088, 1094], .cut 45 [133, 1088], .cut 99 [133, 1088], .cut 99 [133, 1088], .cut 27 [133, 1088, 3142, 1030]] (by decide +kernel)

def nodeState110 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5500ff004400cc00], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound110 : excluded 0xffffffffcccccccc target 5 nodeState110 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x1c73cf3cf1c71d878f78f1d81c778f1c71d70871c73cf1c73cf1c79071c74a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group109_1States : List Position := (readCodes 4 0xa54954643443).map (stepNumber 0xffffffffcccccccc nodeState109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group109_1 : verifiedNodes 0xffffffffcccccccc target 5 group109_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 100 [133, 1088], .cut 100 [133, 1088], .cut 3 [133, 1088, 1094], .cut 3 [2052, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound109 : excluded 0xffffffffcccccccc target 6 nodeState109 :=
  joinSelected (ps := (group109_0States ++ ([nodeState110] ++ (group109_1States ++ [])))) (codes := (readCodes 87 0xa7a3cf3cf0001c71c70003cf3cfa7a1c71c71d81c71c778fbb078f78f1c71c71d8bb01d71d8a7a1d878f00078f78fa7a78f1d80001d84d80004980871c70870870000874d81c70c7087a7a08728f00028f28fa7a28f08700008749782309708778f08708782308749778f487000000797907000907b0fa7ab0fb0f000b0f907a7a907)) (by decide) (by decide) (by decide +kernel) (verified_append group109_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState110] from ⟨nodeBound110, True.intro⟩) (verified_append group109_1 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))))

def group105_4States : List Position := (readCodes 2 0xc32f51).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_4 : verifiedNodes 0xffffffffcccccccc target 6 group105_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133, 1088], .cut 85 [133, 1088, 1094]] (by decide +kernel)

def nodeState111 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x3f3f3f3f0c0ccccc, 0x5555555544444444, 0x5555ffff4444cccc], 4557430887939886284, 1085102592520621068, 3689348813882969292, 1)

def group111_0States : List Position := (readCodes 4 0x264064340040).map (stepNumber 0xffffffffcccccccc nodeState111)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group111_0 : verifiedNodes 0xffffffffcccccccc target 5 group111_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1088, 1094], .cut 24 [133, 1088, 3207, 1127], .cut 59 [133, 1088], .cut 85 [2050, 166, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound111 : excluded 0xffffffffcccccccc target 6 nodeState111 :=
  joinSelected (ps := (group111_0States ++ [])) (codes := (readCodes 37 0x69ca7a000a7a0001c7bb01c7bb02dc2dc823c641c78231c786378f876087087c668260870870c74978230877974dc4dc797000907907000)) (by decide) (by decide) (by decide +kernel) (verified_append group111_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState112 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xc0c0c0c0c0c0000, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 868082074056916992, 1085102592520621068, 3689348813882969292, 2)

def group112_0States : List Position := (readCodes 5 0x64362162352152).map (stepNumber 0xffffffffcccccccc nodeState112)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group112_0 : verifiedNodes 0xffffffffcccccccc target 5 group112_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 101 [133, 1088], .cut 26 [133, 1088, 1094], .cut 45 [133, 1088], .cut 49 [1060, 1061], .cut 48 [133, 1088, 2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound112 : excluded 0xffffffffcccccccc target 6 nodeState112 :=
  joinSelected (ps := (group112_0States ++ [])) (codes := (readCodes 36 0x69c1d878f78f0001c778f1c71d7876087087c668260870870c7097000a7a000a7a0001c70001c78234977974dc4dc7979074a34a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group112_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState113 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x303030300000c0c0, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 3472328295419265216, 1085102592520621068, 3689348813882969292, 3)

def nodeState114 : Position := ([0xcccccccc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff00ccc0cc, 0x333333330000cccc, 0x5555555544444444, 0x5555ffff4444cccc], 3530594504669970636, 71777214291247308, 3472328295419265216, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound114 : excluded 0xffffffffcccccccc target 5 nodeState114 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x69c1d81d8823c641c78231c71d74dc7977974dc1c77971c74dc7877878237974d80870874d84d80870870c70970870874874dc0870872877979079076a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

def group113_0States : List Position := (readCodes 3 0x363163231).map (stepNumber 0xffffffffcccccccc nodeState113)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group113_0 : verifiedNodes 0xffffffffcccccccc target 5 group113_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 1088, 1094], .cut 48 [133, 1088, 1094], .cut 70 [1060, 3109]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound113 : excluded 0xffffffffcccccccc target 6 nodeState113 :=
  joinSelected (ps := ([nodeState114] ++ (group113_0States ++ []))) (codes := (readCodes 35 0x69c2dc2dc823c641c78231c7863000a7a000a7a1c7bb01c7bb078f4d84974974d84d81c74971c70877970000007974a39079074a3)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState114] from ⟨nodeBound114, True.intro⟩) (verified_append group113_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)))

def group105_5States : List Position := (readCodes 4 0xe42d42542c42).map (stepNumber 0xffffffffcccccccc nodeState105)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group105_5 : verifiedNodes 0xffffffffcccccccc target 6 group105_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [133, 1088, 1094], .cut 27 [133, 1088, 3142], .cut 27 [133, 1088, 3142], .cut 101 [133, 1088]] (by decide +kernel)

def nodeState115 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x333333330000cccc, 0x5050505040404040, 0x5555ffff4444cccc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group115_0States : List Position := (readCodes 6 0xb54754652452942542).map (stepNumber 0xffffffffcccccccc nodeState115)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group115_0 : verifiedNodes 0xffffffffcccccccc target 5 group115_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1088, 1094, 1125], .cut 27 [133, 1088, 3142], .cut 6 [2, 166, 1120, 3173], .cut 6 [2050, 166, 1120, 3173], .cut 26 [2052, 166, 1120], .cut 15 [2, 166, 1120]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
