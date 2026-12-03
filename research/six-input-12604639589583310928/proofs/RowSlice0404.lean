import RowSlice0403

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group984_1 : verifiedNodes 0xffffffffcccccccc target 6 group984_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 216 [2082], .cut 216 [2082], .cut 8 [3077, 1027, 3075]] (by decide +kernel)

def nodeState986 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x4cff4cff0ccc0ccc, 0x5555555544444444], 5548237924258811084, 71777214291247308, 5497853134615874572, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound986 : excluded 0xffffffffcccccccc target 6 nodeState986 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x1c73cf1c73cf69c1c769c1c7a2b69c1c769c1c7a6e866866a6e0870878238661c73cf1c73cf7978234dc78f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group984_2States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState984)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group984_2 : verifiedNodes 0xffffffffcccccccc target 6 group984_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [3077, 1027, 3075]] (by decide +kernel)

def nodeState987 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c004c000c000c00, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444], 5476460709967563776, 71777214291247308, 5497853134615874572, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound987 : excluded 0xffffffffcccccccc target 6 nodeState987 :=
  joinSelected (ps := []) (codes := (readCodes 34 0x69c1c769c1c769c1c769c1c7a2b69c1c769c1c7087087823866866babbab8661c73c71c71cf4dc78f2dc2dc78f9072ab2ab907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group984_3States : List Position := (readCodes 8 0xf54e54d54c54f43e43d43c43).map (stepNumber 0xffffffffcccccccc nodeState984)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group984_3 : verifiedNodes 0xffffffffcccccccc target 6 group984_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [3077, 1027, 3075], .cut 64 [3077, 1027, 3075], .cut 24 [3077, 1027, 3075], .cut 72 [2082], .cut 18 [2082], .cut 172 [2117, 1026], .cut 46 [2117, 1026], .cut 18 [2082]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound984 : excluded 0xffffffffcccccccc target 7 nodeState984 :=
  joinSelected (ps := (group984_0States ++ ([nodeState985] ++ (group984_1States ++ ([nodeState986] ++ (group984_2States ++ ([nodeState987] ++ (group984_3States ++ [])))))))) (codes := (readCodes 80 0x86469c69c0008231c71c700082369c69c0008641c71c7000866823087000bab927087000bab8238230008669278660007978237970004dca2b4dc0004dc8234dc000797a2b79700078f82378f0002dcc332dc0002dc8232dc00078fc3378f0009070009070000a38230a30000a3000b8f000907823907)) (by decide) (by decide) (by decide +kernel) (verified_append group984_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState985] from ⟨nodeBound985, True.intro⟩) (verified_append group984_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState986] from ⟨nodeBound986, True.intro⟩) (verified_append group984_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState987] from ⟨nodeBound987, True.intro⟩) (verified_append group984_3 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))

def group978_3States : List Position := (readCodes 1 0x764).map (stepNumber 0xffffffffcccccccc nodeState978)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group978_3 : verifiedNodes 0xffffffffcccccccc target 7 group978_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3076, 1026]] (by decide +kernel)

def nodeState988 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

def group988_0States : List Position := (readCodes 11 0x765665565465b64764364b43843740540).map (stepNumber 0xffffffffcccccccc nodeState988)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group988_0 : verifiedNodes 0xffffffffcccccccc target 6 group988_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [2117], .cut 36 [1061, 2150], .cut 25 [3077, 1027, 3075], .cut 72 [2082], .cut 64 [34], .cut 24 [3077, 1027, 3075], .cut 64 [34, 3110, 1028], .cut 18 [2082], .cut 27 [2117, 1026], .cut 27 [2117, 1026], .cut 27 [2117, 1026]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound988 : excluded 0xffffffffcccccccc target 7 nodeState988 :=
  joinSelected (ps := (group988_0States ++ [])) (codes := (readCodes 75 0x1c70001c769c00069c69c00069c1c70001c700000000086469c69c8231c71c782369c69c8641c71c7000823823bab927923bab8238230009278277978237974dca2b4dc4dc8234dc797a2b79778f82378f2dcc332dc2dc8232dc78fc3378f1e60001e60a38230a30a30000a31e6823823)) (by decide) (by decide) (by decide +kernel) (verified_append group988_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group978_4States : List Position := (readCodes 9 0xf65765e65665d65565c65465f64).map (stepNumber 0xffffffffcccccccc nodeState978)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group978_4 : verifiedNodes 0xffffffffcccccccc target 7 group978_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3076, 1026], .cut 26 [3077], .cut 18 [], .cut 1 [1026], .cut 27 [2117], .cut 26 [5], .cut 27 [2117], .cut 1 [2050], .cut 27 [2117]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound978 : excluded 0xffffffffcccccccc target 8 nodeState978 :=
  joinSelected (ps := (group978_0States ++ ([nodeState979] ++ (group978_1States ++ ([nodeState982] ++ (group978_2States ++ ([nodeState984] ++ (group978_3States ++ ([nodeState988] ++ (group978_4States ++ [])))))))))) (codes := (readCodes 116 0x1c70001c700069c00069c00069c00069c0001c70001c7000000000000000823000823000823000823000000000000000864e3a8240008231c71c7000823e3a8230008641c71c700000000008700000069c69c000bab1c71c7000bab69c69c0000001c71c70007970007970004dc0004dc0004dc0004dc00079700079700078f00078f0002dc0002dc0002dc0002dc00078f00078f0001e80001e80000a30000a30000a3000b8f0001e8000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group978_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState979] from ⟨nodeBound979, True.intro⟩) (verified_append group978_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState982] from ⟨nodeBound982, True.intro⟩) (verified_append group978_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState984] from ⟨nodeBound984, True.intro⟩) (verified_append group978_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState988] from ⟨nodeBound988, True.intro⟩) (verified_append group978_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def group949_5States : List Position := (readCodes 25 0xb65765f64764e64d64564c64f54754e54654d54554c54454f63e63d63c63f53753e53653d53).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_5 : verifiedNodes 0xffffffffcccccccc target 8 group949_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 [], .cut 26 [], .cut 72 [], .cut 72 [], .cut 72 [], .cut 26 [3077], .cut 27 [1029], .cut 46 [], .cut 18 [], .cut 1 [1], .cut 64 [3077], .cut 66 [3077], .cut 66 [3077], .cut 1 [2049], .cut 64 [3077], .cut 64 [3077], .cut 64 [3077], .cut 64 [3077], .cut 66 [3077], .cut 66 [3077], .cut 64 [3077], .cut 64 [3077], .cut 64 [3077], .cut 72 [], .cut 1 [5]] (by decide +kernel)

def group949_6States : List Position := (readCodes 1 0xf65).map (stepNumber 0xffffffffcccccccc nodeState949)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group949_6 : verifiedNodes 0xffffffffcccccccc target 8 group949_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 72 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound949 : excluded 0xffffffffcccccccc target 9 nodeState949 :=
  joinSelected (ps := (group949_0States ++ ([nodeState950] ++ (group949_1States ++ ([nodeState961] ++ (group949_2States ++ ([nodeState965] ++ (group949_3States ++ ([nodeState975] ++ (group949_4States ++ ([nodeState978] ++ (group949_5States ++ (group949_6States ++ []))))))))))))) (codes := (readCodes 232 0x9260008640008640008231c71c70008230008230008641c71c70008640008640008230008230008230008230008640008640004d869c4980000871c708700008769c0870004d81c70c7000087000087000bab000bab000bab000bab0000870000870000878230870008669278660008668238230000879270870004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797000797000ba7000ba7000ba7000ba7000797000797000797823797000c7aa2b82b000c7a823823000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870001d81c71c700078f69c78f00078f1c71c70001d869c1d700078f00078f00000000000000000000000000078f00078f00078f82378f000a7ac33833000a7a82382300078fc3378f00078f0870870002dc4970970002dc08708700078f49748700078fba77870001d87977870001d8ba71d800078f79778f000000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group949_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState950] from ⟨nodeBound950, True.intro⟩) (verified_append group949_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState961] from ⟨nodeBound961, True.intro⟩) (verified_append group949_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState965] from ⟨nodeBound965, True.intro⟩) (verified_append group949_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState975] from ⟨nodeBound975, True.intro⟩) (verified_append group949_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 8 [nodeState978] from ⟨nodeBound978, True.intro⟩) (verified_append group949_5 (verified_append group949_6 (show verifiedNodes 0xffffffffcccccccc target 8 [] from True.intro)))))))))))))

end Rowsffffffffcccccccch11

end SixInput128114
