import RowSlice0319

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState513 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x2222222280808080, 0x33333333c0c0c0c0, 0x5555555544444444], 2459565878077849728, 3689348817116774592, 6148914690950186052, 2)

def group513_0States : List Position := (readCodes 9 0x442741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState513)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group513_0 : verifiedNodes 0xffffffffcccccccc target 6 group513_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 66 [2117, 1088, 2112], .cut 64 [1061, 2150, 1120], .cut 12 [5, 1094], .cut 1 [2049, 2150, 1120], .cut 15 [2117, 1088], .cut 173 [2117, 3136], .cut 15 [2117, 1088], .cut 45 [2117, 1088], .cut 81 [2117, 1088]] (by decide +kernel)

def nodeState514 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x22ff22ff80cc80cc, 0x33333333c0c0c0c0, 0x5555555544444444], 2521772797123657932, 71777214291247308, 2459565878077849728, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound514 : excluded 0xffffffffcccccccc target 6 nodeState514 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c769c1c769c1c769c1c73cf823a2b823a2b69c1c769c1c7823866087087bab866866bab1c73c71c769c823a2b823a6479778f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group513_1States : List Position := (readCodes 12 0xb65765964564b54754743643543443742642).map (stepNumber 0xffffffffcccccccc nodeState513)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group513_1 : verifiedNodes 0xffffffffcccccccc target 6 group513_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1088], .cut 106 [2117, 1088], .cut 64 [34, 2150, 1120], .cut 27 [2117, 1088], .cut 64 [2082, 2150, 1120], .cut 66 [2117, 1088, 2112], .cut 172 [2117, 1088], .cut 17 [1058], .cut 46 [2117, 1088], .cut 46 [2117, 1088], .cut 17 [1058, 2080], .cut 17 [1058, 2080]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound513 : excluded 0xffffffffcccccccc target 7 nodeState513 :=
  joinSelected (ps := (group513_0States ++ ([nodeState514] ++ (group513_1States ++ [])))) (codes := (readCodes 57 0x8240000001c7000000864bab000bab866000866866000866bab000bab797000797c7a000c7ac7a000c7a79700079778f00078f1d80001d81d80001d878f00078f9070009071e60001e61e60001e6907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group513_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState514] from ⟨nodeBound514, True.intro⟩) (verified_append group513_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group456_13States : List Position := (readCodes 1 0xf54).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_13 : verifiedNodes 0xffffffffcccccccc target 7 group456_13States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound456 : excluded 0xffffffffcccccccc target 8 nodeState456 :=
  joinSelected (ps := ([nodeState457] ++ (group456_0States ++ ([nodeState464] ++ (group456_1States ++ ([nodeState467] ++ (group456_2States ++ ([nodeState468] ++ (group456_3States ++ ([nodeState474] ++ (group456_4States ++ ([nodeState477] ++ (group456_5States ++ ([nodeState480] ++ (group456_6States ++ ([nodeState484] ++ (group456_7States ++ ([nodeState485] ++ (group456_8States ++ ([nodeState486] ++ (group456_9States ++ ([nodeState488] ++ (group456_10States ++ ([nodeState492] ++ (group456_11States ++ ([nodeState499] ++ (group456_12States ++ ([nodeState504] ++ ([nodeState505] ++ ([nodeState506] ++ ([nodeState511] ++ ([nodeState513] ++ (group456_13States ++ []))))))))))))))))))))))))))))))))) (codes := (readCodes 240 0x8641c71c700082369c69c0008231c71c700086469c69c00086669c69c000bab1c71c7000bab69c69c0008661c71c7000bab823823000866927866000866823087000bab9270870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0004dc8234dc000797a2b7970007978237970004dca2b4dc0007978667970004dcbab4dc0004dc8664dc000797bab7970001d81c71c700078f69c78f00078f1c71c70001d869c1d70002dc8232dc00078fc3378f00078f82378f0002dcc332dc00078f86678f0002dcc762dc0002dc8662dc00078fc7678f00078fba77870001d87977870001d8ba71d800078f79778f0000e41c71c70009079269070009071c71c70000e4926d180000a3000b8f0009078239070009070009070000a38230a30009070009070000a38660a30000a3000807000907866807000b0f797b07000907ba7907000907797907000b0fba790f000d1778fd07000907a7a90700090778f907000d17a7a917)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState457] from ⟨nodeBound457, True.intro⟩) (verified_append group456_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState464] from ⟨nodeBound464, True.intro⟩) (verified_append group456_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState467] from ⟨nodeBound467, True.intro⟩) (verified_append group456_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState468] from ⟨nodeBound468, True.intro⟩) (verified_append group456_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState474] from ⟨nodeBound474, True.intro⟩) (verified_append group456_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState477] from ⟨nodeBound477, True.intro⟩) (verified_append group456_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState480] from ⟨nodeBound480, True.intro⟩) (verified_append group456_6 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState484] from ⟨nodeBound484, True.intro⟩) (verified_append group456_7 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState485] from ⟨nodeBound485, True.intro⟩) (verified_append group456_8 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState486] from ⟨nodeBound486, True.intro⟩) (verified_append group456_9 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState488] from ⟨nodeBound488, True.intro⟩) (verified_append group456_10 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState492] from ⟨nodeBound492, True.intro⟩) (verified_append group456_11 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState499] from ⟨nodeBound499, True.intro⟩) (verified_append group456_12 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState504] from ⟨nodeBound504, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState505] from ⟨nodeBound505, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState506] from ⟨nodeBound506, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState511] from ⟨nodeBound511, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState513] from ⟨nodeBound513, True.intro⟩) (verified_append group456_13 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))))))))))))))))))))

def nodeState515 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 3689348817116774592, 3233857728, 3689348813882916864, 1)

def group515_0States : List Position := (readCodes 4 0xf50b50750350).map (stepNumber 0xffffffffcccccccc nodeState515)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group515_0 : verifiedNodes 0xffffffffcccccccc target 7 group515_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [2117], .cut 1 [2117, 1088], .cut 1 [2117, 1088]] (by decide +kernel)

def nodeState516 : Position := ([0x40404040, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1077952576, 3233857728, 6148914690950186052, 0)

def group516_0States : List Position := (readCodes 10 0xb30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState516)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group516_0 : verifiedNodes 0xffffffffcccccccc target 6 group516_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [2117, 1088], .cut 12 [2053, 1094], .cut 33 [2117, 1088], .cut 34 [2117, 1088], .cut 34 [2117, 1088], .cut 33 [2117, 1088], .cut 8 [2117, 1088], .cut 133 [1061], .cut 69 [2117, 1088], .cut 8 [2117, 1088]] (by decide +kernel)

def nodeState517 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 1085102593598573644, 1077952576, 1085102592520621068, 1)

def group517_0States : List Position := (readCodes 2 0x730530).map (stepNumber 0xffffffffcccccccc nodeState517)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group517_0 : verifiedNodes 0xffffffffcccccccc target 5 group517_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1093, 2150, 1120], .cut 1 [3141, 2150, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound517 : excluded 0xffffffffcccccccc target 6 nodeState517 :=
  joinSelected (ps := (group517_0States ++ [])) (codes := (readCodes 180 0x8649260c708769c08708792608786469c69c86669c1c7bab9261c7bab69c69c866926866bab087087866927866866087087bab9274d84dc92649c79769c7977979267974dc69c4dc4dc08708779728f2877970870874dc28f08fba7866ba3797bab797797866797ba7baba661d89261d878f69c78f78f92678f1d869c1d82dc08708778f49748778f0870872dc4970971d88661d878fc7678f78f86678f1d8c761d878fba77871d87977871d8ba71d878f79778f0e469c84780792680780769c8070e4926d180a30870878078238078070870870a38230a31e60009078078668078070008071e6866c58a0f797a07807ba7807807797807a0fba780fc1778fc07807a7a80780778f807c17a7a817)) (by decide) (by decide) (by decide +kernel) (verified_append group517_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
