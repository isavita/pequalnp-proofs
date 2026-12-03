import RowSlice0383

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group869_4 : verifiedNodes 0xffffffffcccccccc target 6 group869_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2082], .cut 116 [5, 1088], .cut 72 [1056], .cut 24 [5, 1088, 1092], .cut 24 [2050, 38, 1120], .cut 72 [1056]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound869 : excluded 0xffffffffcccccccc target 7 nodeState869 :=
  joinSelected (ps := (group869_0States ++ ([nodeState870] ++ (group869_1States ++ ([nodeState871] ++ (group869_2States ++ ([nodeState872] ++ (group869_3States ++ ([nodeState873] ++ (group869_4States ++ [])))))))))) (codes := (readCodes 84 0x926926000bb0bb0000926926000bb0bb086492669c823bb069c823926823864bb0863000000927866e3a826087926087087e3a0878669268660000004d8000823823087000087ba7000ba7797000797797000797ba7000ba71d80001d878f00078f78f00078f1d80001d81e80001e89070009079070009071e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group869_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState870] from ⟨nodeBound870, True.intro⟩) (verified_append group869_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState871] from ⟨nodeBound871, True.intro⟩) (verified_append group869_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState872] from ⟨nodeBound872, True.intro⟩) (verified_append group869_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState873] from ⟨nodeBound873, True.intro⟩) (verified_append group869_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))

def nodeState874 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c08080808, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 868082073989548040, 1085102592520621068, 3689348815028241476, 2)

def group874_0States : List Position := (readCodes 9 0x432731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState874)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group874_0 : verifiedNodes 0xffffffffcccccccc target 6 group874_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 25 [1093, 38, 1120], .cut 12 [5, 1088], .cut 25 [3141, 38, 1120], .cut 6 [5, 1088], .cut 47 [4, 1088], .cut 6 [5, 1088], .cut 6 [5, 1088, 2052], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState875 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xcff0cff08cc08cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 936481537020135628, 71777214291247308, 868082073989548040, 1)

def group875_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xffffffffcccccccc nodeState875)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group875_0 : verifiedNodes 0xffffffffcccccccc target 5 group875_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088, 2052]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound875 : excluded 0xffffffffcccccccc target 6 nodeState875 :=
  joinSelected (ps := (group875_0States ++ [])) (codes := (readCodes 45 0x1c71c78238634d80870874d84d80870874d8926b2e926b2e823000823a2b08728f08728f4dcb2e9264dc4dc82b8234dc08728f08728f79778f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group875_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group874_1States : List Position := (readCodes 15 0x754b63763363a63963563163863953553b43743732632).map (stepNumber 0xffffffffcccccccc nodeState874)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group874_1 : verifiedNodes 0xffffffffcccccccc target 6 group874_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 38 [5, 1088], .cut 204 [5, 1088], .cut 204 [5, 1088], .cut 116 [5, 1088], .cut 62 [1058], .cut 26 [5, 1088], .cut 66 [5, 1088, 1092], .cut 116 [5, 1088], .cut 66 [5, 1088, 1092], .cut 66 [2050, 38, 1120], .cut 26 [5, 1088], .cut 116 [5, 1088], .cut 26 [5, 1088], .cut 17 [1058]] (by decide +kernel)

def nodeState876 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xc0c0c0c08080808, 0x3030303040404040, 0x3333333344444444, 0x5555555544444444], 3472328296497168448, 1085102592520621068, 3689348815028241476, 3)

def nodeState877 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3333333344444444, 0x3c3c3c3c48484848, 0x5555555544444444], 4340410370486716488, 868082073989548040, 3472328296497168448, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound877 : excluded 0xffffffffcccccccc target 5 nodeState877 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x4d80870874d80c70c79238670874d80874d808728708708f0874870870970878070871e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound876 : excluded 0xffffffffcccccccc target 6 nodeState876 :=
  joinSelected (ps := ([nodeState877] ++ [])) (codes := (readCodes 22 0x49849892686786608708782692700008728708708f0874870870970878070870e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState877] from ⟨nodeBound877, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group874_2States : List Position := (readCodes 2 0xb65865).map (stepNumber 0xffffffffcccccccc nodeState874)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group874_2 : verifiedNodes 0xffffffffcccccccc target 6 group874_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [5, 1088, 2052], .cut 72 [1056, 2051]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound874 : excluded 0xffffffffcccccccc target 7 nodeState874 :=
  joinSelected (ps := (group874_0States ++ ([nodeState875] ++ (group874_1States ++ ([nodeState876] ++ (group874_2States ++ [])))))) (codes := (readCodes 81 0x9261c7927bb01c7927926926000bb0bae866e3a826087926087087e3a0878669268660000008270000000000009269260000000000009269260000008230000004d87970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f9070009070e40000e40e40000e4907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group874_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState875] from ⟨nodeBound875, True.intro⟩) (verified_append group874_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState876] from ⟨nodeBound876, True.intro⟩) (verified_append group874_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState878 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3030303040404040, 0x3333333344444444, 0x5555555544444444], 3472328296497168448, 1085102592520621068, 3689348815028241476, 3)

def group878_0States : List Position := (readCodes 6 0x541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState878)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group878_0 : verifiedNodes 0xffffffffcccccccc target 6 group878_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [5, 1088, 3076], .cut 24 [5, 1088], .cut 62 [], .cut 1 [2113, 38, 1120], .cut 63 [5, 1088], .cut 13 [5, 1088]] (by decide +kernel)

def nodeState879 : Position := ([0xcccccccc, 0xcfcf00008c8c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 228487965215884, 281470681795788, 3472328296497168448, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound879 : excluded 0xffffffffcccccccc target 6 nodeState879 :=
  joinSelected (ps := []) (codes := (readCodes 53 0x69c69c8238634d84974974d84d84974974d84dc7977974dc4dc7977974dc4974dc49769792678f78fd2682378f78fc33bb0926bb0926823c33823927087087bab497ba7797ba77971d89070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group878_1States : List Position := (readCodes 2 0x442741).map (stepNumber 0xffffffffcccccccc nodeState878)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group878_1 : verifiedNodes 0xffffffffcccccccc target 6 group878_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [5, 1088], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState880 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x30ff30ff40cc40cc, 0x3333333344444444, 0x5555555544444444], 3530594505743679692, 71777214291247308, 3472328296497168448, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound880 : excluded 0xffffffffcccccccc target 6 nodeState880 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c71c7823863926bb0926bb0823a2b823a2b4d80870874d84d80870874d8bab08708728f926797797b26823797797b274dc2dc78f78f2dc2ec9079072ec)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group878_2States : List Position := (readCodes 3 0x543742642).map (stepNumber 0xffffffffcccccccc nodeState878)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group878_2 : verifiedNodes 0xffffffffcccccccc target 6 group878_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 55 [5, 1088], .cut 62 [1058]] (by decide +kernel)

def nodeState881 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3030303040404040, 0x3333333344444444, 0x3f3f3f3f4c4c4c4c, 0x5555555544444444], 4557430889017789516, 1085102592520621068, 3472328296497168448, 1)

def group881_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState881)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group881_0 : verifiedNodes 0xffffffffcccccccc target 5 group881_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
