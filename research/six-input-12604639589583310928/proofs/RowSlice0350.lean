import RowSlice0349

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group675_3States : List Position := (readCodes 6 0x973873b63a63963863).map (stepNumber 0xffffffffcccccccc nodeState675)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group675_3 : verifiedNodes 0xffffffffcccccccc target 7 group675_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3141], .cut 1 [3141, 1157], .cut 16 [1091, 3141], .cut 1 [3141], .cut 34 [3141], .cut 45 [3141]] (by decide +kernel)

def nodeState678 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group678_0States : List Position := (readCodes 2 0x42132).map (stepNumber 0xffffffffcccccccc nodeState678)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group678_0 : verifiedNodes 0xffffffffcccccccc target 6 group678_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141], .cut 36 []] (by decide +kernel)

def nodeState679 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xfafafaf00888888, 0x3333333300000000, 0x5555555544444444], 1130315197656369288, 48038393170921608, 1085102592318504960, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound679 : excluded 0xffffffffcccccccc target 6 nodeState679 :=
  joinSelected (ps := []) (codes := (readCodes 48 0x82469c82369ce3a69c1c71c78239278239274d80870874d80878668230870874d84d808749c79779769c79782b8237977974dcc7a79708708f08728778f1d81d878fb8f0e40a3b8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group678_1States : List Position := (readCodes 2 0x342242).map (stepNumber 0xffffffffcccccccc nodeState678)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group678_1 : verifiedNodes 0xffffffffcccccccc target 6 group678_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [1124, 32], .cut 36 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound678 : excluded 0xffffffffcccccccc target 7 nodeState678 :=
  joinSelected (ps := (group678_0States ++ ([nodeState679] ++ (group678_1States ++ [])))) (codes := (readCodes 46 0x86469c82369c4d80870874d8087927823087e3a69ce3a69c8239278239278661c78648238648234d80874d80870000000000004dc79700079778f1d81d878fb8f1e81e8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group678_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState679] from ⟨nodeBound679, True.intro⟩) (verified_append group678_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group675_4States : List Position := (readCodes 13 0xa65965b74a74974874b64a64964864b54754b73).map (stepNumber 0xffffffffcccccccc nodeState675)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group675_4 : verifiedNodes 0xffffffffcccccccc target 7 group675_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [3141], .cut 12 [1124], .cut 1 [69, 1157], .cut 1 [1124, 98], .cut 24 [1124, 3174], .cut 25 [1124, 3174], .cut 1 [1124, 2146], .cut 26 [1124], .cut 36 [1124], .cut 36 [1124], .cut 26 [1124], .cut 24 [1124, 3174], .cut 25 [1124, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound675 : excluded 0xffffffffcccccccc target 8 nodeState675 :=
  joinSelected (ps := (group675_0States ++ (group675_1States ++ ([nodeState676] ++ (group675_2States ++ (group675_3States ++ ([nodeState678] ++ (group675_4States ++ [])))))))) (codes := (readCodes 231 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c7087823087000927927000823823087927087000e3ae3a0001c71c7000e3ae3a0001c71c70008238230009279270008238230009279270000008660001c71c700069c69c0001c71c700069c69c000823823000e3be3b000823823000e3be3b0000870870000000000000870870000000000000000000000000000000000000000000000001c71c7ba73cf3c7ba71c71c70003cf1cfba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f287ba7000ba7000000000000000000ba7000ba70000007971d81c71c700069c69c0001c71c71d869c1d71d88231d8000c338330008238231d8c331d81d80870870004970970000870871d84974871d80001d80000000000000000001d80001d800000078f000ba7ba71d80001d8000000000b8f000b8fb8f000b8f000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group675_0 (verified_append group675_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState676] from ⟨nodeBound676, True.intro⟩) (verified_append group675_2 (verified_append group675_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState678] from ⟨nodeBound678, True.intro⟩) (verified_append group675_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))

def group661_3States : List Position := (readCodes 19 0xc61f51e51d51c51f41e41d41c41f31731e31631d31531c31431f21e21).map (stepNumber 0xffffffffcccccccc nodeState661)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group661_3 : verifiedNodes 0xffffffffcccccccc target 8 group661_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3141], .cut 3 [3141], .cut 6 [], .cut 6 [3141], .cut 7 [], .cut 71 [], .cut 6 [], .cut 6 [3141], .cut 6 [3141], .cut 6 [3141], .cut 6 [3141], .cut 13 [1093], .cut 6 [3141], .cut 6 [3141], .cut 48 [3141], .cut 48 [3141], .cut 19 [3141], .cut 48 [3141], .cut 33 [3141]] (by decide +kernel)

def nodeState680 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group680_0States : List Position := (readCodes 19 0x672572472732632532432b71771b61661b70770370670570870470070).map (stepNumber 0xffffffffcccccccc nodeState680)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group680_0 : verifiedNodes 0xffffffffcccccccc target 7 group680_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [3141], .cut 0 [3141], .cut 45 [3141], .cut 36 [3141], .cut 0 [3141], .cut 36 [3141], .cut 36 [3141], .cut 71 [2052], .cut 15 [3141], .cut 34 [3141], .cut 1 [3141, 3109], .cut 34 [3141], .cut 8 [1028], .cut 9 [1028], .cut 8 [1028], .cut 9 [1028], .cut 3 [3, 3174], .cut 45 [3141], .cut 3 [2051, 3174]] (by decide +kernel)

def nodeState681 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

def group681_0States : List Position := (readCodes 6 0x373173363263163063).map (stepNumber 0xffffffffcccccccc nodeState681)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group681_0 : verifiedNodes 0xffffffffcccccccc target 6 group681_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [], .cut 158 [], .cut 9 [3141], .cut 9 [1028, 4], .cut 36 [2176, 1028], .cut 26 [1028, 3076]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound681 : excluded 0xffffffffcccccccc target 7 nodeState681 :=
  joinSelected (ps := (group681_0States ++ [])) (codes := (readCodes 46 0x3cf1c73cf1c78241c78231c7823a2ba2b8234980870870c708728f28f0870879278230870001c70001c70000000000008239278239278667971d878f78f1d81e8b8fb8f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group681_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group680_1States : List Position := (readCodes 23 0xa73673273973573173873473073b63763363a63963563163863b53a53953853b43743).map (stepNumber 0xffffffffcccccccc nodeState680)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group680_1 : verifiedNodes 0xffffffffcccccccc target 7 group680_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1028], .cut 1 [69, 1061], .cut 1 [65, 1061], .cut 24 [3141, 1061], .cut 25 [3141, 1061], .cut 1 [2113, 1061], .cut 26 [1028], .cut 36 [2176], .cut 71 [2052], .cut 36 [2176], .cut 36 [2176], .cut 26 [1028], .cut 71 [2052], .cut 26 [1028], .cut 36 [3141], .cut 36 [3141], .cut 71 [2052], .cut 36 [2176], .cut 71 [2052], .cut 36 [2176], .cut 36 [], .cut 36 [3141], .cut 36 [2176]] (by decide +kernel)

def nodeState682 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050f0f04444cccc, 0x5555555544444444], 5787390435899264204, 1085102592318504960, 6149102338071383244, 3)

def group682_0States : List Position := (readCodes 24 0xb65a65965865754654554454753653553453752652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState682)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group682_0 : verifiedNodes 0xffffffffcccccccc target 6 group682_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133], .cut 36 [3141], .cut 36 [2176], .cut 36 [1093], .cut 6 [], .cut 6 [3141, 1061, 3073], .cut 6 [], .cut 26 [3076], .cut 8 [], .cut 38 [1028], .cut 8 [], .cut 77 [], .cut 12 [], .cut 27 [], .cut 12 [], .cut 12 [1028, 3075], .cut 48 [2113], .cut 16 [3108, 1060, 3073], .cut 48 [65], .cut 24 [3141, 1061, 3073], .cut 26 [], .cut 6 [1028], .cut 6 [2052], .cut 36 [3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound682 : excluded 0xffffffffcccccccc target 7 nodeState682 :=
  joinSelected (ps := (group682_0States ++ [])) (codes := (readCodes 108 0x1c71c7000e3a69c0001c71c7000e3ae3a8649268248231c71c78239268238641c71c78230008239270009279270009278230008234d8e3a4d80871c7087087e3a0874d81c70c74d80004d80870000870870000874d80004d8087823087c76927927c768238230879270874dc0004dc7970007977970007974dc0004dca7a0001d878f00078f78f00078fa7a000a7a4f40000a3b8f000b8fb8f000b8f4f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group682_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
