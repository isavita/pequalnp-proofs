import RowSlice0390

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState911 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf000f080c080c0, 0xff00ff00cc00cc, 0xff00ff88cc88cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 67555027362808000, 71777216572983500, 1085102592520621068, 2)

def group911_0States : List Position := (readCodes 4 0x354342332132).map (stepNumber 0xffffffffcccccccc nodeState911)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group911_0 : verifiedNodes 0xffffffffcccccccc target 6 group911_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1152], .cut 1 [67, 2086, 1184], .cut 12 [67], .cut 68 [3, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound911 : excluded 0xffffffffcccccccc target 7 nodeState911 :=
  joinSelected (ps := (group911_0States ++ [])) (codes := (readCodes 43 0x8241c78231c7a2e1c728f1c728f92782328f1c7b2e1c769c823a2b823a2b0001c7b2e1c7b2e9278239278230870000004dc0004dc78f1d81d878fb8f1e81e8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group911_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group909_4States : List Position := (readCodes 25 0xe64d64c64f54e54d54c54f63b63e63a63d63963c63863f53b53e53a53d53953c53853f43b43).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_4 : verifiedNodes 0xffffffffcccccccc target 7 group909_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [3139], .cut 68 [3], .cut 1 [], .cut 1 [2053, 1152], .cut 1 [2053, 1152], .cut 1 [2053, 1152], .cut 40 [2053, 1152], .cut 40 [2053, 1152], .cut 1 [], .cut 1 [2053, 1152], .cut 1 [3], .cut 41 [2053, 1152], .cut 56 [1029], .cut 36 [1120], .cut 56 [2053], .cut 187 [2053], .cut 1 [3075], .cut 187 [2053], .cut 24 [2053, 1152], .cut 24 [2053, 1152], .cut 25 [2053, 1152], .cut 24 [2053, 1152], .cut 26 [2053, 1152], .cut 27 [5, 1152], .cut 46 [1120]] (by decide +kernel)

def nodeState912 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff88cc88cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5555555544444444], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group912_0States : List Position := (readCodes 6 0x363263163063262162).map (stepNumber 0xffffffffcccccccc nodeState912)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group912_0 : verifiedNodes 0xffffffffcccccccc target 6 group912_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [3139], .cut 8 [2053, 1152], .cut 8 [], .cut 46 [3139], .cut 8 [2053, 1152], .cut 8 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound912 : excluded 0xffffffffcccccccc target 7 nodeState912 :=
  joinSelected (ps := (group912_0States ++ [])) (codes := (readCodes 26 0x1c78248238238638239279278230870000000000004dc0000004dc1d878f78f1d80a3b8fb8f0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group912_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group909_5States : List Position := (readCodes 4 0xf65e65d65c65).map (stepNumber 0xffffffffcccccccc nodeState909)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group909_5 : verifiedNodes 0xffffffffcccccccc target 7 group909_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2053, 1152], .cut 66 [2053, 1152], .cut 64 [2053, 1152], .cut 64 [2053, 1152]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound909 : excluded 0xffffffffcccccccc target 8 nodeState909 :=
  joinSelected (ps := (group909_0States ++ ([nodeState910] ++ (group909_1States ++ (group909_2States ++ (group909_3States ++ ([nodeState911] ++ (group909_4States ++ ([nodeState912] ++ (group909_5States ++ [])))))))))) (codes := (readCodes 312 0x8649268240008231c71c70008239268230008641c71c70004d8e3a4980000871c7087000087e3a0870004d81c70c70000878230870008669278660008668238230000879270870000001c71c7000000b2eb2e0000001c71c7000000b2e3cf000000823823000000a2ba2b000000823823000000a2ba2b00000008708700000028f28f00000008708700000028f28f0004dc1c71c7000000b2e3c70000001c71c70004dcb2e4dc0004dc8234dc000000a2ba2b0000008238230004dca2b4dc0000000870870004dc28f28f0004dc08708700000028f28f0000000007970001d81c71c700078fd3678f00078f1c71c70001d8d361d700078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078f00078f0001d80001d80001d80001d800078f00078f00078f00078f0001d84dc1d80001d80001d800078f4dc78f0000e41c71c7000b8f926b8f000b8f1c71c70000e49260e3000000000907000b8f0870870000a38660a30000a3087087000b8f866b8f000b8f000b8f0000a30000a30000a30000a3000b8f000b8f000b8f4dcb8f0000a30000a30000a34dc4dc000b8f000b8f0004b378f78f000b8fa7ab8f000b8f78f78f0004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group909_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState910] from ⟨nodeBound910, True.intro⟩) (verified_append group909_1 (verified_append group909_2 (verified_append group909_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState911] from ⟨nodeBound911, True.intro⟩) (verified_append group909_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState912] from ⟨nodeBound912, True.intro⟩) (verified_append group909_5 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group908_1States : List Position := (readCodes 13 0xf40b40e40a40d40940c40840f30b30e30a30d30).map (stepNumber 0xffffffffcccccccc nodeState908)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group908_1 : verifiedNodes 0xffffffffcccccccc target 8 group908_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [], .cut 35 [], .cut 35 [], .cut 8 [], .cut 187 [2053], .cut 12 [], .cut 12 [2053], .cut 27 [], .cut 35 [], .cut 27 [], .cut 27 [5], .cut 12 [], .cut 35 []] (by decide +kernel)

def nodeState913 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 3689348816173566088, 2290649224, 3689348813882916864, 1)

def group913_0States : List Position := (readCodes 10 0xd30c30f20e20d20c20f10e10d10c10).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_0 : verifiedNodes 0xffffffffcccccccc target 7 group913_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 37 [], .cut 7 [2053, 1088], .cut 0 [2053, 1088], .cut 2 [2053, 1088], .cut 8 [2053, 1088], .cut 9 [2053, 1088], .cut 112 [], .cut 11 [2053, 1088], .cut 12 [2053, 1088], .cut 155 [1056]] (by decide +kernel)

def nodeState914 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group914_0States : List Position := (readCodes 25 0xa60960560160860b50750350a50950550150850940540b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState914)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group914_0 : verifiedNodes 0xffffffffcccccccc target 6 group914_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [2053, 1088], .cut 1 [69, 2086, 1120], .cut 6 [133, 2086, 1120], .cut 13 [2053, 1088], .cut 13 [2053, 1088], .cut 6 [3205, 2086, 1120], .cut 8 [2053, 1088], .cut 68 [2053, 1088], .cut 112 [2117], .cut 8 [2053, 1088], .cut 65 [2053, 1088], .cut 1 [1093, 2086, 1120], .cut 36 [2112, 1089], .cut 26 [1061], .cut 26 [2117, 1094], .cut 62 [1061], .cut 35 [2117], .cut 12 [], .cut 12 [], .cut 12 [2053, 1088], .cut 35 [2117], .cut 36 [1056, 97], .cut 46 [2117, 1089], .cut 36 [1056, 97], .cut 36 [2112, 1089]] (by decide +kernel)

def group914_1States : List Position := (readCodes 14 0xb61761561861751a51951551151b41741b60760360).map (stepNumber 0xffffffffcccccccc nodeState914)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group914_1 : verifiedNodes 0xffffffffcccccccc target 6 group914_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [3232, 1088], .cut 17 [3232, 1088], .cut 18 [3232, 1088], .cut 12 [2053, 1088], .cut 12 [2053, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 2085], .cut 35 [2117], .cut 1 [2117], .cut 35 [2117], .cut 36 [2117, 1089], .cut 36 [2117, 1089], .cut 36 [2117, 1089]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound914 : excluded 0xffffffffcccccccc target 7 nodeState914 :=
  joinSelected (ps := (group914_0States ++ (group914_1States ++ []))) (codes := (readCodes 201 0x864926824823bb08238239261c7864bb01c7866e3a826bab926826babe3abab866926866bab823823866927866866823823bab9279234dc9264dc797b2e7977979267974dcb2e4dc7978237974dca2b4dc4dc8234dc797a2b7977978667974dcbab4dc4dc8664dc797bab7971d89261d878fd3678f78f92678f1d8d361d878f82378f1d8c331d81d88231d878fc3378f78f86678f2dcc762dc2dc8662dc78fc7678f78fba77871d87977871d8ba71d878f79778f0000000a40a39260a30a3000e1c000926e1c0a30000a30008238230000000000a38230a30000000e60000000000009269260000000000009269260000000000008238230000000000008238230000000870007977970004dc4dc0007977970004dc4dc00078f78f0002dc2dc00078f78f0002dc2dc000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group914_0 (verified_append group914_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group913_1States : List Position := (readCodes 14 0xc21f50750e50d50550c50f40740e40d40540c40f30).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_1 : verifiedNodes 0xffffffffcccccccc target 7 group913_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 120 [1056], .cut 1 [2053, 1088], .cut 1 [1061], .cut 16 [2052], .cut 35 [], .cut 1 [], .cut 1 [2053, 1088], .cut 35 [], .cut 36 [1056], .cut 36 [1056], .cut 1 [2053, 1088], .cut 36 [1056], .cut 36 [1056], .cut 3 [2053, 1088]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
