import RowSlice0318

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound505 : excluded 0xffffffffcccccccc target 7 nodeState505 :=
  joinSelected (ps := (group505_0States ++ [])) (codes := (readCodes 66 0x1c7864e3a82482369c69c823e3a82386469c69c823000823927000927927000927823000823000000bab4dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a39070009079070009070a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group505_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState506 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1111111140404040, 0x33333333c0c0c0c0, 0x5555555544444444], 1229782939038924864, 3689348817116774592, 6148914690950186052, 0)

def group506_0States : List Position := (readCodes 9 0x442741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState506)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group506_0 : verifiedNodes 0xffffffffcccccccc target 6 group506_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117, 1088, 64], .cut 64 [2117, 1088], .cut 12 [2053, 1094], .cut 1 [1, 2150, 1120], .cut 33 [2117, 1088], .cut 34 [2117, 1088], .cut 33 [2117, 1088], .cut 34 [2117, 1088], .cut 41 [2117, 1088]] (by decide +kernel)

def nodeState507 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x11ff11ff40cc40cc, 0x33333333c0c0c0c0, 0x5555555544444444], 1296775005707452620, 71777214291247308, 1229782939038924864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound507 : excluded 0xffffffffcccccccc target 6 nodeState507 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x1c769c1c769c1c73cf1c769c823a2b823a6c69c1c769c1c7823866087087bab866866bab1c77971c71cf823797797a234dc2dc78f78f2dc2ab9079072ab)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group506_1States : List Position := (readCodes 3 0x443742642).map (stepNumber 0xffffffffcccccccc nodeState506)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group506_1 : verifiedNodes 0xffffffffcccccccc target 6 group506_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 41 [2117, 1088], .cut 152 [2117, 1088], .cut 64 [2117, 1088]] (by decide +kernel)

def nodeState508 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x1f1f1f1f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 2242545358738312268, 1085102592520621068, 1229782939038924864, 1)

def group508_0States : List Position := (readCodes 4 0x643443730530).map (stepNumber 0xffffffffcccccccc nodeState508)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group508_0 : verifiedNodes 0xffffffffcccccccc target 5 group508_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [1093, 2150, 1120], .cut 64 [3141, 2150, 1120], .cut 66 [2117, 1088, 64, 1029], .cut 25 [2117, 1088, 64, 1029]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound508 : excluded 0xffffffffcccccccc target 6 nodeState508 :=
  joinSelected (ps := (group508_0States ++ [])) (codes := (readCodes 72 0x864e3a0c708769c087087e3a08786469c69c86669c1c7babbb01c7bab69c69c866bb0866bab087087866000866866087087bab0004d8ba7866ba3797bab797797866797ba7baba661d88661d878fc7678f78f86678f1d8c761d81e60001e68078668078070008071e6866c58)) (by decide) (by decide) (by decide +kernel) (verified_append group508_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState509 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x1f1f1f1f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 2242545358738312268, 1085102592520621068, 1229782939038924864, 1)

def group509_0States : List Position := (readCodes 2 0x54253).map (stepNumber 0xffffffffcccccccc nodeState509)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group509_0 : verifiedNodes 0xffffffffcccccccc target 5 group509_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [2117, 1088, 64, 1029], .cut 66 [2117, 1088, 64]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound509 : excluded 0xffffffffcccccccc target 6 nodeState509 :=
  joinSelected (ps := (group509_0States ++ [])) (codes := (readCodes 33 0x82469c82369c1c71c769cbb082392782300069cbb069cbb0823000087087866ba7797797ba71d878f78f1d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group509_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState510 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x1111111140404040, 0x1f1f1f1f4c4c4c4c, 0x33333333c0c0c0c0, 0x5555555544444444], 2242545358738312268, 1085102592520621068, 1229782939038924864, 1)

def group510_0States : List Position := (readCodes 1 0x343).map (stepNumber 0xffffffffcccccccc nodeState510)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group510_0 : verifiedNodes 0xffffffffcccccccc target 5 group510_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound510 : excluded 0xffffffffcccccccc target 6 nodeState510 :=
  joinSelected (ps := (group510_0States ++ [])) (codes := (readCodes 26 0x86469c86369cbab69c8668648664d84d8e3a087000ba3797797a661d878f78f1d81e6807807c58)) (by decide) (by decide) (by decide +kernel) (verified_append group510_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group506_2States : List Position := (readCodes 12 0x765a65965565b64764b54754743a43643243).map (stepNumber 0xffffffffcccccccc nodeState506)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group506_2 : verifiedNodes 0xffffffffcccccccc target 6 group506_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [2117, 1088], .cut 64 [2117, 1088], .cut 64 [2117, 1088, 64], .cut 64 [2117, 1088, 64], .cut 172 [2117, 1088], .cut 172 [2117, 1088], .cut 18 [2117, 1088], .cut 18 [2117, 1088], .cut 17 [1058], .cut 17 [1058], .cut 172 [2117, 1088], .cut 18 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound506 : excluded 0xffffffffcccccccc target 7 nodeState506 :=
  joinSelected (ps := (group506_0States ++ ([nodeState507] ++ (group506_1States ++ ([nodeState508] ++ ([nodeState509] ++ ([nodeState510] ++ (group506_2States ++ [])))))))) (codes := (readCodes 63 0x86400086400069c69c0000008630000001c70000008238660008660000000000000000008660008664dc0004dc7970007977970007974dc0004dc1d80001d878f00078f78f00078f1d80001d80a30000a39070009079070009070a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group506_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState507] from ⟨nodeBound507, True.intro⟩) (verified_append group506_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState508] from ⟨nodeBound508, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState509] from ⟨nodeBound509, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState510] from ⟨nodeBound510, True.intro⟩) (verified_append group506_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def nodeState511 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x77777777c4c4c4c4], 8608480569028035780, 3689348817116774592, 6148914690950186052, 1)

def group511_0States : List Position := (readCodes 11 0x662562462761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState511)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group511_0 : verifiedNodes 0xffffffffcccccccc target 6 group511_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2117, 1088], .cut 66 [2117, 1088, 1095], .cut 12 [1061], .cut 66 [2117, 1088, 3143], .cut 15 [2117, 1088], .cut 46 [2117, 1088], .cut 15 [2117, 1088], .cut 61 [3109], .cut 8 [2117, 1088], .cut 46 [2117, 1088], .cut 8 [2117, 1088]] (by decide +kernel)

def nodeState512 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x77007700c400c400], 8574984535685514240, 71777214291247308, 8608480569028035780, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound512 : excluded 0xffffffffcccccccc target 6 nodeState512 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x1c73cf3cf1c7823a2ba2b8231c78231c7863866babbab8668261c7bab1c78238660870877971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group511_1States : List Position := (readCodes 14 0xb65765b64764b54654b63763363663563863463063).map (stepNumber 0xffffffffcccccccc nodeState511)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group511_1 : verifiedNodes 0xffffffffcccccccc target 6 group511_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 66 [2, 2150, 1120], .cut 66 [2, 2150, 1120], .cut 46 [2117, 1088], .cut 36 [2117, 1088], .cut 66 [2050, 2150, 1120], .cut 36 [2117, 1088], .cut 36 [2117, 1088], .cut 46 [2117, 1088], .cut 46 [2117, 1088], .cut 46 [2117, 1088], .cut 18 [2117, 1088], .cut 46 [2117, 1088], .cut 172 [2117, 1088], .cut 46 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound511 : excluded 0xffffffffcccccccc target 7 nodeState511 :=
  joinSelected (ps := (group511_0States ++ ([nodeState512] ++ (group511_1States ++ [])))) (codes := (readCodes 60 0x69c0000008640001c71c78230008230000000008660008668660008660000000004dc0004dc7970007977970007974dc0004dc2dc0002dc78f00078f78f00078f2dc0002dc0e40000e49070009079070009070e40000e4)) (by decide) (by decide) (by decide +kernel) (verified_append group511_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState512] from ⟨nodeBound512, True.intro⟩) (verified_append group511_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
