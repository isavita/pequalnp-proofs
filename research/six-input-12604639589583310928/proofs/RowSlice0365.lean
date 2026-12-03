import RowSlice0364

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound755 : excluded 0xffffffffcccccccc target 7 nodeState755 :=
  joinSelected (ps := (group755_0States ++ [])) (codes := (readCodes 78 0x3cfa6c69c69c82300082382369c69ca6c000a6b8231c71c79270009279271c71c7823000823a6e69c69c49800049849869c498a6e000a6e0000000870001c71c77970007977971c71c70000001cf1d81c71c778fd3678f78f1c71c71d8d361d71e61c71c79079269079071c71c71e6926d18)) (by decide) (by decide) (by decide +kernel) (verified_append group755_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState756 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5050505040404040, 0x5555555544444444, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group756_0States : List Position := (readCodes 3 0x375352052).map (stepNumber 0xffffffffcccccccc nodeState756)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group756_0 : verifiedNodes 0xffffffffcccccccc target 6 group756_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1061, 1060], .cut 106 [1061, 1124], .cut 56 [2, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound756 : excluded 0xffffffffcccccccc target 7 nodeState756 :=
  joinSelected (ps := (group756_0States ++ [])) (codes := (readCodes 32 0x69c0001c7a6c823823a6c824823823863823927927823a6e4d84d8a6e0870007977970001d878f78f1d81e69079071e6)) (by decide) (by decide) (by decide +kernel) (verified_append group756_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group754_2States : List Position := (readCodes 25 0xf65b65765f64764e64664d64564c64464f54e54654d54c54454f63763e63663d63563c63463).map (stepNumber 0xffffffffcccccccc nodeState754)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group754_2 : verifiedNodes 0xffffffffcccccccc target 7 group754_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 54 [1061], .cut 106 [1061], .cut 27 [1061], .cut 27 [1061, 3108], .cut 46 [1061], .cut 195 [1061], .cut 27 [1061], .cut 106 [1061], .cut 29 [1027], .cut 29 [1027], .cut 36 [1061, 2177], .cut 29 [1027], .cut 29 [1027], .cut 29 [1027], .cut 29 [1027], .cut 106 [1061], .cut 36 [1061], .cut 36 [1061, 2177], .cut 106 [1061], .cut 106 [1061], .cut 36 [1061], .cut 106 [1061], .cut 1 [2051, 1094], .cut 56 [1061], .cut 56 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound754 : excluded 0xffffffffcccccccc target 8 nodeState754 :=
  joinSelected (ps := (group754_0States ++ (group754_1States ++ ([nodeState755] ++ ([nodeState756] ++ (group754_2States ++ [])))))) (codes := (readCodes 128 0x3cf000a6c000a6c000823000823000823000823000a6c000a6c0008641c71c70008230008230008231c71c7000864000863000a6e000a6e000087000087000087000087000a6e000a6e0004d80004980000871c70870000870000870004d81c70c7000bab823823000087927087000087823087000bab9279230000000004dc0000001c71c70007970007970002dc0002dc00078f00078f00078f00078f0002dc0002dc0003ee0003ee0009070009070009070009070003ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group754_0 (verified_append group754_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState755] from ⟨nodeBound755, True.intro⟩) (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState756] from ⟨nodeBound756, True.intro⟩) (verified_append group754_2 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))

def group689_7States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState689)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group689_7 : verifiedNodes 0xffffffffcccccccc target 8 group689_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [1061]] (by decide +kernel)

def nodeState757 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group757_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_0 : verifiedNodes 0xffffffffcccccccc target 7 group757_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [1061]] (by decide +kernel)

def nodeState758 : Position := ([0x44004400, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 1140868096, 3435973836, 6124988952853103616, 0)

def nodeState759 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 71777215432115404, 1140868096, 71777214291247308, 1)

def group759_0States : List Position := (readCodes 1 0x252).map (stepNumber 0xffffffffcccccccc nodeState759)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group759_0 : verifiedNodes 0xffffffffcccccccc target 5 group759_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound759 : excluded 0xffffffffcccccccc target 6 nodeState759 :=
  joinSelected (ps := (group759_0States ++ [])) (codes := (readCodes 78 0x1cf1c78231c7863797a2b7978234980870870c708728708f0878230870879231c73c71c74dc7970007974dc8234dc4dca640874dc087a661c778f1c71d71d878f78778782378f78fc230870970874870dc78f78f3d81c79071c7d1890790f7979070a30870e6087807b0f907907c5cd07907907917)) (by decide) (by decide) (by decide +kernel) (verified_append group759_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group758_0States : List Position := (readCodes 5 0x261161370360350).map (stepNumber 0xffffffffcccccccc nodeState758)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group758_0 : verifiedNodes 0xffffffffcccccccc target 6 group758_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 196 [2052], .cut 41 [1061, 3110], .cut 41 [1061, 3110], .cut 9 [3, 1094], .cut 112 [1061]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound758 : excluded 0xffffffffcccccccc target 7 nodeState758 :=
  joinSelected (ps := ([nodeState759] ++ (group758_0States ++ []))) (codes := (readCodes 73 0xb2e1c78231c7863823a2ba2b8234980870870c708728f28f0878230870879233c71c74dcba78234dc4dca6408728f08728f1c778f1c71d71d878f78f1d882378f78fc2308709708748778f1d81d878f1c79071c7d1890700000000000000028f08728f08700078f1d878f1d8b0f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState759] from ⟨nodeBound759, True.intro⟩) (verified_append group758_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group757_1States : List Position := (readCodes 3 0x650d50550).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_1 : verifiedNodes 0xffffffffcccccccc target 7 group757_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061], .cut 182 [1061], .cut 112 [1061]] (by decide +kernel)

def nodeState760 : Position := ([0x88cc88cc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 2295105740, 3435973836, 6124988952853103616, 2)

def group760_0States : List Position := (readCodes 3 0x361160350).map (stepNumber 0xffffffffcccccccc nodeState760)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group760_0 : verifiedNodes 0xffffffffcccccccc target 6 group760_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 196 [4], .cut 41 [1061, 1062], .cut 9 [3, 2054, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound760 : excluded 0xffffffffcccccccc target 7 nodeState760 :=
  joinSelected (ps := (group760_0States ++ [])) (codes := (readCodes 77 0xb2e1c78231c7863823a2ba2b8234980870870c708728f28f0878230870879233c71c74dcba78234dc4dca6408728f08728f1c778f1c71d71d878f78f1d882378f78fc2308709708748778f1d81d878f1c7b0f1c79260001c79261c792600000008728f08728f4dcc7a4dcc7a1d878f1d878f907)) (by decide) (by decide) (by decide +kernel) (verified_append group760_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group757_2States : List Position := (readCodes 7 0x651d51551c51451f50750).map (stepNumber 0xffffffffcccccccc nodeState757)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group757_2 : verifiedNodes 0xffffffffcccccccc target 7 group757_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [1061], .cut 9 [1061, 36], .cut 3 [4, 1094], .cut 4 [1061, 3108], .cut 34 [1061], .cut 97 [1061], .cut 3 [2052, 1094]] (by decide +kernel)

def nodeState761 : Position := ([0xcccccccc, 0xaaff000088cc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5500550044004400, 0x5555555544444444], 188012193417420, 281470681795788, 6124988952853103616, 2)

def group761_0States : List Position := (readCodes 4 0x362161331131).map (stepNumber 0xffffffffcccccccc nodeState761)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group761_0 : verifiedNodes 0xffffffffcccccccc target 6 group761_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1061, 3108], .cut 1 [3172, 1094, 3141], .cut 41 [1061, 1061], .cut 34 [2144, 2053, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound761 : excluded 0xffffffffcccccccc target 7 nodeState761 :=
  joinSelected (ps := (group761_0States ++ [])) (codes := (readCodes 60 0x69c1c78231c7863823a2ba2b8234980870870c708728f28f0878230870879233c71c74dc7978234dc4dca6408728f08728f1c778f1c7d360001c7d361c7d36000823a2b823a2b08728f08728f0004dc0004dc1d8b0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group761_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

end Rowsffffffffcccccccch11

end SixInput128114
