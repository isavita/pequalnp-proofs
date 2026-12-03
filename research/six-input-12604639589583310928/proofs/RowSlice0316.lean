import RowSlice0315

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound484 : excluded 0xffffffffcccccccc target 7 nodeState484 :=
  joinSelected (ps := (group484_0States ++ (group484_1States ++ []))) (codes := (readCodes 120 0x8641c71c782369c69c8231c71c786469c69c0001c71c70003cf3cf0001c71c70003cf3cf00082382300000000000082382300000000086669c69c0001c71c700069c69c8661c71c7000823823866927866866823087000927087000000bab4dc1c71c70003cf3cf0001c71c74dc3cf3cf4dc8234dcc7aa2b82bc7a8238234dca2b4dc0000007970008668664dc0004dc78f00078f1d80001d81d80001d878f00078fb0f000b0f907000907907000907b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group484_0 (verified_append group484_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group456_7States : List Position := (readCodes 1 0xe32).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_7 : verifiedNodes 0xffffffffcccccccc target 7 group456_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

def nodeState485 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def group485_0States : List Position := (readCodes 25 0x964b54854b63a63963863b53a53953853b43743b62862932532731631531431730630530430).map (stepNumber 0xffffffffcccccccc nodeState485)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group485_0 : verifiedNodes 0xffffffffcccccccc target 6 group485_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [1061], .cut 9 [2117, 1088], .cut 8 [2117, 1088], .cut 12 [3139, 1094], .cut 3 [68, 2150, 1120], .cut 103 [69, 1088], .cut 3 [2116, 2150, 1120], .cut 6 [3139, 2150, 1120], .cut 1 [1091, 2150, 1120], .cut 38 [2117, 1088], .cut 41 [3139, 2150, 1120], .cut 77 [2117, 1088], .cut 50 [2117, 1088], .cut 1 [67, 2150, 1120], .cut 1 [2117, 1088], .cut 116 [1061], .cut 1 [3139, 2150, 1120], .cut 1 [2117, 1088], .cut 26 [2117, 1088], .cut 104 [2117, 1088], .cut 46 [2117, 1088], .cut 26 [2117, 1088], .cut 24 [3139, 2150, 1120], .cut 24 [3139, 2150, 1120], .cut 27 [3139, 2150, 1120]] (by decide +kernel)

def group485_1States : List Position := (readCodes 1 0xa64).map (stepNumber 0xffffffffcccccccc nodeState485)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group485_1 : verifiedNodes 0xffffffffcccccccc target 6 group485_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 99 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound485 : excluded 0xffffffffcccccccc target 7 nodeState485 :=
  joinSelected (ps := (group485_0States ++ (group485_1States ++ []))) (codes := (readCodes 114 0x8641c71c782369c69c8231c71c786469c69c86669c69c0001c71c700069c69c8661c71c700082382386692786686682308700092708700069c69c0001c71c700069c69c0001c71c7000a2ba2b000823823000a2ba2b000823823000000bab0001c71c77973cf3c77971c71c70003cf1cfba7823823797a2b797797823797ba7a2bb270000004dc78f00078f2dc0002dc2dc0002dc78f00078f9070009072ab0002ab2ab0002ab907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group485_0 (verified_append group485_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group456_8States : List Position := (readCodes 1 0xc42).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_8 : verifiedNodes 0xffffffffcccccccc target 7 group456_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 81 [2117, 1088]] (by decide +kernel)

def nodeState486 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x33ff33ffc0ccc0cc, 0x5555555544444444], 3746770588539863244, 71777214291247308, 3689348817116774592, 1)

def group486_0States : List Position := (readCodes 20 0x965865b54754753653553453b52752b42642751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState486)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group486_0 : verifiedNodes 0xffffffffcccccccc target 6 group486_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088], .cut 1 [2117, 1088, 1191], .cut 12 [1061], .cut 1 [2117, 1088, 3239], .cut 4 [2117, 1088], .cut 147 [2117, 1088], .cut 4 [2117, 1088], .cut 61 [3109], .cut 8 [2117, 1088], .cut 68 [2117, 1088], .cut 81 [2117, 1088], .cut 68 [2117, 1088], .cut 1 [67, 2150, 1120], .cut 9 [2117, 1088], .cut 1 [3139, 2150, 1120], .cut 8 [2117, 1088], .cut 8 [2117, 1088], .cut 8 [2117, 1088], .cut 17 [1058], .cut 46 [2117, 1088]] (by decide +kernel)

def nodeState487 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x22aa22aa80888088, 0x33333333c0c0c0c0, 0x5555555544444444], 2497847059026575496, 3746770588539863244, 6148914690950186052, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound487 : excluded 0xffffffffcccccccc target 6 nodeState487 :=
  joinSelected (ps := []) (codes := (readCodes 21 0x1c7864823864823bab866866bab7974dcc7a79778f1d81d878f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group486_1States : List Position := (readCodes 1 0xb65).map (stepNumber 0xffffffffcccccccc nodeState486)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group486_1 : verifiedNodes 0xffffffffcccccccc target 6 group486_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 68 [2117, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound486 : excluded 0xffffffffcccccccc target 7 nodeState486 :=
  joinSelected (ps := (group486_0States ++ ([nodeState487] ++ (group486_1States ++ [])))) (codes := (readCodes 108 0x1c71c700069c69c0001c71c700069c69c8641c71c782369c69c8231c71c786469c69c000000a2b86669c69cbab1c71c7bab69c69c8661c71c7bab000bab866000866866000866bab000babbab823823866927866866823087bab927087c7a1c71c77973cf3c77971c71c7c7a3cf1cf0000004dc0008238237970007972dc0002dc78f00078f78f00078f2dc0002dc2ab0002ab9070009079070009072ab0002ab)) (by decide) (by decide) (by decide +kernel) (verified_append group486_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState487] from ⟨nodeBound487, True.intro⟩) (verified_append group486_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group456_9States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState456)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group456_9 : verifiedNodes 0xffffffffcccccccc target 7 group456_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2117, 1088]] (by decide +kernel)

def nodeState488 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33003300c000c000, 0x33333333c0c0c0c0, 0x5555555544444444], 3674993374248615936, 71777214291247308, 3689348817116774592, 3)

def group488_0States : List Position := (readCodes 11 0x443942542741641541441740640540440).map (stepNumber 0xffffffffcccccccc nodeState488)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group488_0 : verifiedNodes 0xffffffffcccccccc target 6 group488_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1088, 3077], .cut 1 [2117, 1088], .cut 12 [101, 1094], .cut 1 [2117, 1088], .cut 4 [2117, 1088], .cut 82 [2117, 3136], .cut 4 [2117, 1088], .cut 43 [2117, 1088], .cut 8 [2117, 1088], .cut 68 [2117, 1088], .cut 1 [2117, 1088]] (by decide +kernel)

def nodeState489 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x3f0f3f0fcc0ccc0c, 0x5555555544444444], 4543919886120569868, 1085102592520621068, 3674993374248615936, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound489 : excluded 0xffffffffcccccccc target 6 nodeState489 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x3cf1c73cf1c71c769c1c769c92782382392769c1c769c1c786682392728f28fba74dc7977971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group488_1States : List Position := (readCodes 5 0x864b54754743643).map (stepNumber 0xffffffffcccccccc nodeState488)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group488_1 : verifiedNodes 0xffffffffcccccccc target 6 group488_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2117, 1088], .cut 1 [2117, 1088, 3077], .cut 81 [2117, 1088], .cut 8 [2117, 1088], .cut 152 [2117, 1088]] (by decide +kernel)

def nodeState490 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x5555555544444444, 0x77557755c444c444], 8598910273782596676, 3674993374248615936, 6148914690950186052, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound490 : excluded 0xffffffffcccccccc target 6 nodeState490 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c78648238238643cf8233cf864866babbab8664dc7977974dc1d878f78f1d80e49079070e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group488_2States : List Position := (readCodes 1 0xa64).map (stepNumber 0xffffffffcccccccc nodeState488)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group488_2 : verifiedNodes 0xffffffffcccccccc target 6 group488_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 106 [2117, 1088]] (by decide +kernel)

def nodeState491 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333c0c0c0c0, 0x4455445504440444, 0x5555555544444444], 4923916899533980740, 3674993374248615936, 6148914690950186052, 3)

end Rowsffffffffcccccccch11

end SixInput128114
