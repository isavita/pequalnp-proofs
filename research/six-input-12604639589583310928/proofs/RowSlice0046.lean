import RowSlice0045

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound39 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState39 :=
  joinSelected (ps := (group39_0States ++ [])) (codes := (readCodes 78 0x3cf1d89261d778f1c71c778f92678f1d81c71c71d80001d878f00078f78f00078f1d80001d84d80004984971c71c74970004974d81c71c7497000497bbb000bbbbbb000bbb497000497bbbc3348749778f487497c33497bbb78f78f000000797917000917b8f000b8fb8f000b8f917000917)) (by decide) (by decide) (by decide +kernel) (verified_append group39_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group37_2States : List Position := (readCodes 5 0xc42f32e32d32c32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [], .cut 2 [], .cut 7 [2084], .cut 14 [2148]] (by decide +kernel)

def nodeState40 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5555505044444040, 0x5f5f50504c4c4040], 6872299862198337600, 1085086035421691904, 6148909171917209664, 1)

def group40_0States : List Position := (readCodes 24 0xb54754753653553453643443b52752b42642b51751351651551851451051750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState40)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group40_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group40_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2181, 1088], .cut 2 [], .cut 8 [2181, 1088], .cut 2 [], .cut 13 [2181, 1088], .cut 13 [2181, 1088], .cut 29 [], .cut 12 [2181, 1088], .cut 13 [2181, 1088], .cut 12 [2181, 1088], .cut 12 [2181, 1088], .cut 23 [], .cut 15 [2148], .cut 22 [2115], .cut 1 [2148, 3106], .cut 22 [2115], .cut 31 [], .cut 32 [2148], .cut 7 [2084], .cut 2 [2051], .cut 7 [2084], .cut 2 [3], .cut 1 [2049, 2181], .cut 15 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound40 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState40 :=
  joinSelected (ps := (group40_0States ++ [])) (codes := (readCodes 60 0x1c71d80001d878f00078f78f00078f1d80001d81d869c1d878f00078f78f69c78f1d80001d80000004d800069c69c4970004970000000007970007977970007970000000001e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group40_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group37_3States : List Position := (readCodes 1 0xe42).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_3 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [2148]] (by decide +kernel)

def nodeState41 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group41_0States : List Position := (readCodes 18 0xb54754653453743643543443942542741641541441740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState41)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group41_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group41_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3073], .cut 2 [], .cut 2 [3073], .cut 2 [], .cut 5 [2115], .cut 29 [], .cut 5 [2115], .cut 23 [], .cut 1 [2148, 1058], .cut 22 [2115], .cut 7 [2084], .cut 2 [2051], .cut 7 [2084], .cut 2 [3], .cut 33 [2148], .cut 31 [], .cut 14 [2148], .cut 1 [1, 2181]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound41 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState41 :=
  joinSelected (ps := (group41_0States ++ [])) (codes := (readCodes 54 0x1c71d869c1d878f00078f78f69c78f1d80001d81d80001d878f00078f78f00078f1d80001d80000004974dc0004dc7970007977970007974dc0004dc1e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group41_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def group37_4States : List Position := (readCodes 1 0xc43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

def nodeState42 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x5555505044444040, 0x77777070cccc4040], 8608472842516578368, 3689345505899053056, 6148909171917209664, 1)

def group42_0States : List Position := (readCodes 17 0x652552852452052b51751351651551851451051750650550450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState42)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group42_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group42_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2181, 1088], .cut 1 [2148, 1061], .cut 8 [2181, 1088], .cut 1 [2148, 3109], .cut 13 [2181, 1088], .cut 13 [2181, 1088], .cut 22 [2115], .cut 12 [2181, 1088], .cut 13 [2181, 1088], .cut 12 [2181, 1088], .cut 12 [2181, 1088], .cut 22 [2115], .cut 15 [2148], .cut 15 [2148], .cut 2 [2051], .cut 2 [2051], .cut 15 [2148]] (by decide +kernel)

def nodeState43 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0x33333030cccc0000, 0x5555505044444040, 0x70707070c0c04040], 8102099359211995200, 1085086035421691904, 8608472842516578368, 3)

def group43_0States : List Position := (readCodes 2 0x632432).map (stepNumber 0xfffff0f0ccccc0c0 nodeState43)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group43_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 4 group43_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 32 [2148, 1089]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound43 : excluded 0xfffff0f0ccccc0c0 target 5 nodeState43 :=
  joinSelected (ps := (group43_0States ++ [])) (codes := (readCodes 60 0x69c4971c77a04d81c77a049749769c4d84983dc49749778fbbb78f78f4974873dcbbb4873dc69c3dc78f00078f78f69c78f3dc0003dc4dc497497797bbb6977974974974dcbbb4dc1e8497497b8fc66b8fb8f497b8f1e8c664e6)) (by decide) (by decide) (by decide +kernel) (verified_append group43_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 4 [] from True.intro))

def group42_1States : List Position := (readCodes 8 0xb54754b53753b43643b52752).map (stepNumber 0xfffff0f0ccccc0c0 nodeState42)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group42_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group42_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 [], .cut 22 [2115], .cut 32 [2148], .cut 22 [2115], .cut 2 [3], .cut 22 [2115], .cut 2 [1027], .cut 32 [2148]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound42 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState42 :=
  joinSelected (ps := (group42_0States ++ ([nodeState43] ++ (group42_1States ++ [])))) (codes := (readCodes 48 0x1c70000001d800069c69c78f00078f0000000004970004974970004970000000000000000007970007977970007970000000001e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group42_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [nodeState43] from ⟨nodeBound43, True.intro⟩) (verified_append group42_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))))

def group37_5States : List Position := (readCodes 1 0xe43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState37)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group37_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group37_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 31 []] (by decide +kernel)

def nodeState44 : Position := ([0xccccc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x33333030cccc0000, 0x4444404000004040, 0x5555505044444040], 4919127336617525312, 3689345505899053056, 6148909171917209664, 3)

def group44_0States : List Position := (readCodes 16 0xb54754943543742642542442741641541441740640540440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState44)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group44_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group44_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3], .cut 1 [2148, 1061], .cut 8 [2181, 1088], .cut 1 [2148, 3109], .cut 5 [2115], .cut 19 [], .cut 5 [2115], .cut 19 [], .cut 14 [2148], .cut 31 [], .cut 14 [2148], .cut 2 [3], .cut 2 [2051], .cut 22 [2115], .cut 33 [2148], .cut 2 [3075]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound44 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState44 :=
  joinSelected (ps := (group44_0States ++ [])) (codes := (readCodes 42 0x1c700000078f497000497bbb000bbbbbb000bbb497000497797000797ba7000ba7ba7000ba7797000797917000917b8f000b8fb8f000b8f917000917)) (by decide) (by decide) (by decide +kernel) (verified_append group44_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound37 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState37 :=
  joinSelected (ps := (group37_0States ++ ([nodeState38] ++ (group37_1States ++ ([nodeState39] ++ (group37_2States ++ ([nodeState40] ++ (group37_3States ++ ([nodeState41] ++ (group37_4States ++ ([nodeState42] ++ (group37_5States ++ ([nodeState44] ++ []))))))))))))) (codes := (readCodes 160 0x1d869c1d700078f1c71c700078f69c78f0001d81c71c70004d869c4980004971c71c700049769c4970004d81c71c7000bbbc3348700049778f487000497c33497000bbb78f78f0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000ba71d81d800079778f78f0007971d8787000ba778f7870007974974970004dcbbb4dc0004dc497497000797bbb6970001e81c71c7000b8f926b8f000b8f1c71c70001e8926918000b8f78f78f00091792791700091778f907000b8f927907000b8f497b8f000000c664e6000000497497000b8fc66b8f000b8f797b87000917ba7b87000917797797000b8fba7b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group37_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState38] from ⟨nodeBound38, True.intro⟩) (verified_append group37_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState39] from ⟨nodeBound39, True.intro⟩) (verified_append group37_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState40] from ⟨nodeBound40, True.intro⟩) (verified_append group37_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState41] from ⟨nodeBound41, True.intro⟩) (verified_append group37_4 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState42] from ⟨nodeBound42, True.intro⟩) (verified_append group37_5 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState44] from ⟨nodeBound44, True.intro⟩) (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))))))))))))

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
