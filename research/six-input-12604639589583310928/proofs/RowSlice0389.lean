import RowSlice0388

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group903_0 : verifiedNodes 0xffffffffcccccccc target 6 group903_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [1027]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound903 : excluded 0xffffffffcccccccc target 7 nodeState903 :=
  joinSelected (ps := (group903_0States ++ [])) (codes := (readCodes 30 0xb2ea2c823823a6b823927926823a2e4d84d8a6e087926797797b261d878f78f1d80e39261e70e31c71c7000926)) (by decide) (by decide) (by decide +kernel) (verified_append group903_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group902_1States : List Position := (readCodes 12 0xb76776775675575475665465774674574474).map (stepNumber 0xffffffffcccccccc nodeState902)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group902_1 : verifiedNodes 0xffffffffcccccccc target 7 group902_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [5], .cut 27 [2053], .cut 46 [3232], .cut 27 [2053], .cut 64 [5, 1060], .cut 64 [5, 1060], .cut 1 [5], .cut 1 [5, 1060], .cut 1 [5], .cut 16 [4, 1059], .cut 1 [5, 2084], .cut 56 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound902 : excluded 0xffffffffcccccccc target 8 nodeState902 :=
  joinSelected (ps := (group902_0States ++ ([nodeState903] ++ (group902_1States ++ [])))) (codes := (readCodes 99 0xb2ea6c000a6c823000823823000823a6c000a6c864926824823000823823926823864000863a6e000a6e087000087087000087a6e000a6e4d80004d80879260870870000874d89264d80878230878669278668668238230879270870000004dc0009269267970007972dc0002dc78f00078f78f00078f2dc0002dc2ec0002ec0e40000e40e40000e42ec0002ec000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group902_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState903] from ⟨nodeBound903, True.intro⟩) (verified_append group902_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))

def group776_7States : List Position := (readCodes 1 0xe63).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_7 : verifiedNodes 0xffffffffcccccccc target 8 group776_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [5]] (by decide +kernel)

def nodeState904 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group904_0States : List Position := (readCodes 25 0x563762662562462761a61661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffcccccccc nodeState904)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group904_0 : verifiedNodes 0xffffffffcccccccc target 7 group904_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5], .cut 8 [5], .cut 41 [5], .cut 8 [3075], .cut 41 [5], .cut 8 [3075], .cut 8 [], .cut 8 [5], .cut 8 [3075], .cut 41 [3077], .cut 9 [5], .cut 41 [3077], .cut 8 [5], .cut 9 [5], .cut 9 [5], .cut 182 [3232], .cut 112 [], .cut 112 [], .cut 112 [3075], .cut 9 [5], .cut 3 [5, 37], .cut 34 [5], .cut 3 [5, 2085], .cut 34 [5], .cut 1 [5, 1060]] (by decide +kernel)

def group904_1States : List Position := (readCodes 6 0x574764664564464963).map (stepNumber 0xffffffffcccccccc nodeState904)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group904_1 : verifiedNodes 0xffffffffcccccccc target 7 group904_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [2053], .cut 26 [5], .cut 58 [2053], .cut 26 [5], .cut 55 [5], .cut 27 [2053, 1060]] (by decide +kernel)

def nodeState905 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group905_0States : List Position := (readCodes 2 0x176160).map (stepNumber 0xffffffffcccccccc nodeState905)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group905_0 : verifiedNodes 0xffffffffcccccccc target 6 group905_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3075], .cut 8 [5, 3108]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound905 : excluded 0xffffffffcccccccc target 7 nodeState905 :=
  joinSelected (ps := (group905_0States ++ [])) (codes := (readCodes 29 0x926b2e000926823a2ba2b8238239279268230874dc92e9264dc1d878f78f1d80e39261e70e31c71c7000926)) (by decide) (by decide) (by decide +kernel) (verified_append group905_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group904_2States : List Position := (readCodes 8 0xb76776675475765665565465).map (stepNumber 0xffffffffcccccccc nodeState904)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group904_2 : verifiedNodes 0xffffffffcccccccc target 7 group904_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5], .cut 16 [4, 3107], .cut 1 [5], .cut 1 [5, 3108], .cut 64 [5, 3108], .cut 64 [5, 3108], .cut 41 [5], .cut 1 [5, 36]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound904 : excluded 0xffffffffcccccccc target 8 nodeState904 :=
  joinSelected (ps := (group904_0States ++ (group904_1States ++ ([nodeState905] ++ (group904_2States ++ []))))) (codes := (readCodes 102 0xb2e864926824823000823823926823864000863823000823a2b000a2ba2b000a2b8230008234d80004d80879260870870000874d89264d808700008728f00028f28f00028f0870000870878230878669278668668238230879270870000007971d80001d878f00078f78f00078f1d80001d80e40000e40000000000000000000e40000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group904_0 (verified_append group904_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState905] from ⟨nodeBound905, True.intro⟩) (verified_append group904_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))

def group776_8States : List Position := (readCodes 6 0xd64c64f54e54d54c54).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_8 : verifiedNodes 0xffffffffcccccccc target 8 group776_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 24 [5], .cut 24 [5], .cut 25 [5], .cut 24 [5], .cut 26 [5], .cut 27 [2053]] (by decide +kernel)

def nodeState906 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xa0a0a0a08080808, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 723401728347080712, 1085102592520621068, 6148914690950186052, 2)

def group906_0States : List Position := (readCodes 25 0xb75775974574b64a64964864b54754743643543443742642542442741641541441940540140).map (stepNumber 0xffffffffcccccccc nodeState906)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group906_0 : verifiedNodes 0xffffffffcccccccc target 7 group906_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1029], .cut 62 [2050], .cut 27 [1029], .cut 12 [5], .cut 36 [3232], .cut 12 [5], .cut 36 [3232], .cut 6 [5], .cut 170 [5], .cut 6 [5], .cut 6 [5, 2083], .cut 56 [5], .cut 171 [4], .cut 56 [5], .cut 46 [3232], .cut 26 [5], .cut 1 [5, 35], .cut 64 [5, 67], .cut 16 [4, 2082], .cut 66 [5, 2083], .cut 64 [5, 3139], .cut 27 [2053], .cut 1 [5, 1059], .cut 26 [5], .cut 26 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound906 : excluded 0xffffffffcccccccc target 8 nodeState906 :=
  joinSelected (ps := (group906_0States ++ [])) (codes := (readCodes 72 0x864926864823bb0823823926823864bb0864000000826000000e3a0008648640008238230008648640008238230000004d87970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078f1e80001e80e40000e40e40000e41e80001e8000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group906_0 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))

def nodeState907 : Position := ([0x44444444, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group907_0States : List Position := (readCodes 25 0x463762662562462761a61661261961561161461b60760360a60660260960560160860460060).map (stepNumber 0xffffffffcccccccc nodeState907)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group907_0 : verifiedNodes 0xffffffffcccccccc target 7 group907_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [5], .cut 26 [5], .cut 26 [5], .cut 26 [], .cut 26 [5], .cut 26 [], .cut 26 [], .cut 26 [5], .cut 26 [], .cut 36 [1093], .cut 72 [], .cut 26 [3077], .cut 26 [5], .cut 72 [], .cut 72 [], .cut 18 [], .cut 62 [], .cut 62 [], .cut 62 [3074], .cut 72 [], .cut 6 [5, 37], .cut 34 [5], .cut 6 [5, 2085], .cut 34 [5], .cut 8 [5]] (by decide +kernel)

def group907_1States : List Position := (readCodes 13 0xb76776675475765665565465964564763663563).map (stepNumber 0xffffffffcccccccc nodeState907)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group907_1 : verifiedNodes 0xffffffffcccccccc target 7 group907_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 77 [2053], .cut 8 [5], .cut 55 [5], .cut 1 [5, 1059], .cut 27 [2053], .cut 64 [5], .cut 16 [4, 3106], .cut 64 [5], .cut 64 [5, 3107], .cut 64 [5, 3107], .cut 64 [5, 3107], .cut 26 [5], .cut 1 [5, 35]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound907 : excluded 0xffffffffcccccccc target 8 nodeState907 :=
  joinSelected (ps := (group907_0States ++ (group907_1States ++ []))) (codes := (readCodes 78 0x926864e3a824823000823823e3a8238640008638230008239270009279270009278230008230000000874dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80e40000e40000000000000000000e40000e4000000000000000000000000000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group907_0 (verified_append group907_1 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))

end Rowsffffffffcccccccch11

end SixInput128114
