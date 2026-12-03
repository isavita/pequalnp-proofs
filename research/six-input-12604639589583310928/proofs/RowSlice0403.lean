import RowSlice0402

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState978 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 6872316418219314188, 1085102592520621068, 6148914689804861440, 1)

def group978_0States : List Position := (readCodes 19 0x562c62462f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffcccccccc nodeState978)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group978_0 : verifiedNodes 0xffffffffcccccccc target 7 group978_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [69], .cut 12 [3077, 1027], .cut 36 [], .cut 36 [2117], .cut 1 [2117], .cut 36 [2117], .cut 36 [], .cut 36 [2117], .cut 2 [68], .cut 216 [], .cut 7 [2116], .cut 13 [3077, 2051], .cut 2 [2116], .cut 216 [], .cut 7 [68], .cut 216 [], .cut 8 [], .cut 162 [3077, 1027], .cut 9 [2115]] (by decide +kernel)

def nodeState979 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c, 0x5fff5fff0ccc0ccc], 6917353101700369612, 71777214291247308, 6872316418219314188, 1)

def group979_0States : List Position := (readCodes 3 0x64373362).map (stepNumber 0xffffffffcccccccc nodeState979)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group979_0 : verifiedNodes 0xffffffffcccccccc target 6 group979_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 9 [67, 2148], .cut 72 [2115], .cut 24 [3077, 1027, 1029]] (by decide +kernel)

def nodeState980 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x5fff5fff0ccc0ccc], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

def group980_0States : List Position := (readCodes 1 0x364).map (stepNumber 0xffffffffcccccccc nodeState980)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group980_0 : verifiedNodes 0xffffffffcccccccc target 5 group980_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound980 : excluded 0xffffffffcccccccc target 6 nodeState980 :=
  joinSelected (ps := (group980_0States ++ [])) (codes := (readCodes 25 0x3cf1c71c73cf00069c1c769c1c70870878238668234dc4dc82b78f2dc2dc78f9070a30a3907)) (by decide) (by decide) (by decide +kernel) (verified_append group980_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group979_1States : List Position := (readCodes 1 0x74).map (stepNumber 0xffffffffcccccccc nodeState979)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group979_1 : verifiedNodes 0xffffffffcccccccc target 6 group979_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3077, 1027]] (by decide +kernel)

def nodeState981 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4ccc4ccc0ccc0ccc, 0x5555555544444444, 0x5f5f5f5f0c0c0c0c], 5533882481403235532, 3689348813882916864, 6917353101700369612, 3)

def group981_0States : List Position := (readCodes 2 0x364064).map (stepNumber 0xffffffffcccccccc nodeState981)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group981_0 : verifiedNodes 0xffffffffcccccccc target 5 group981_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3076, 1026], .cut 64 [34]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound981 : excluded 0xffffffffcccccccc target 6 nodeState981 :=
  joinSelected (ps := (group981_0States ++ [])) (codes := (readCodes 28 0x1c769c69c1c70008238230001c73cf1c73cf8239238238277977974dc82b78f1d81d878f1e60a30a3823)) (by decide) (by decide) (by decide +kernel) (verified_append group981_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group979_2States : List Position := (readCodes 1 0x376).map (stepNumber 0xffffffffcccccccc nodeState979)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group979_2 : verifiedNodes 0xffffffffcccccccc target 6 group979_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound979 : excluded 0xffffffffcccccccc target 7 nodeState979 :=
  joinSelected (ps := (group979_0States ++ ([nodeState980] ++ (group979_1States ++ ([nodeState981] ++ (group979_2States ++ [])))))) (codes := (readCodes 42 0x3cf1c71c73cf1c769c69c1c70008238230000008238230008241c78231c700008769c1c769c1c78238278239237970004dc78f1d81d878f3f00a30a33f0)) (by decide) (by decide) (by decide +kernel) (verified_append group979_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState980] from ⟨nodeBound980, True.intro⟩) (verified_append group979_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState981] from ⟨nodeBound981, True.intro⟩) (verified_append group979_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group978_1States : List Position := (readCodes 3 0x762e62662).map (stepNumber 0xffffffffcccccccc nodeState978)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group978_1 : verifiedNodes 0xffffffffcccccccc target 7 group978_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 8 [3077, 1027], .cut 9 [67]] (by decide +kernel)

def nodeState982 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5f005f000c000c00, 0x5f5f5f5f0c0c0c0c], 6845575887409122304, 71777214291247308, 6872316418219314188, 3)

def group982_0States : List Position := (readCodes 3 0x74363063).map (stepNumber 0xffffffffcccccccc nodeState982)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group982_0 : verifiedNodes 0xffffffffcccccccc target 6 group982_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3139, 3110, 1028], .cut 9 [3077, 1027], .cut 24 [3077, 1027, 3077]] (by decide +kernel)

def nodeState983 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444, 0x5f005f000c000c00], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound983 : excluded 0xffffffffcccccccc target 6 nodeState983 :=
  joinSelected (ps := []) (codes := (readCodes 28 0x1c769c69c1c7823a2ba2b82369c1c769c1c7087087823866797a2b82379778f2dc2dc78f9070a30a3907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group982_1States : List Position := (readCodes 1 0x376).map (stepNumber 0xffffffffcccccccc nodeState982)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group982_1 : verifiedNodes 0xffffffffcccccccc target 6 group982_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound982 : excluded 0xffffffffcccccccc target 7 nodeState982 :=
  joinSelected (ps := (group982_0States ++ ([nodeState983] ++ (group982_1States ++ [])))) (codes := (readCodes 43 0x1c769c69c1c71c769c69c1c7000823823000823a2ba2b8238241c78231c7087000babbab00069c1c769c1c78238278239234dc78f2dc2dc78f0a32ab2ab0a3)) (by decide) (by decide) (by decide +kernel) (verified_append group982_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState983] from ⟨nodeBound983, True.intro⟩) (verified_append group982_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group978_2States : List Position := (readCodes 21 0xe64664d64564c64864464064f54e54d54c54f63b63763f53b53e53d53c53853).map (stepNumber 0xffffffffcccccccc nodeState978)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group978_2 : verifiedNodes 0xffffffffcccccccc target 7 group978_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3077, 1027], .cut 26 [3077, 1027], .cut 27 [2117], .cut 27 [2117], .cut 27 [2117], .cut 27 [2117], .cut 36 [1093], .cut 72 [], .cut 72 [], .cut 64 [3077, 1027], .cut 66 [3077, 1027], .cut 64 [3077, 1027], .cut 64 [3077, 1027], .cut 64 [34], .cut 64 [34], .cut 24 [3077, 1027], .cut 24 [3077, 1027], .cut 24 [3077, 1027], .cut 24 [3077, 1027], .cut 64 [3106], .cut 24 [3077, 1027]] (by decide +kernel)

def nodeState984 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x5555555544444444], 5497853134615874572, 3689348813882916864, 6872316418219314188, 3)

def group984_0States : List Position := (readCodes 7 0xc41f40740e40d40540c40).map (stepNumber 0xffffffffcccccccc nodeState984)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group984_0 : verifiedNodes 0xffffffffcccccccc target 6 group984_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [3077, 1027, 3075], .cut 36 [], .cut 36 [2117, 1026], .cut 36 [2117, 1026], .cut 36 [1061], .cut 219 [2084], .cut 216 [2082]] (by decide +kernel)

def nodeState985 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x4c4c4c4c0c0c0c0c, 0x4c4cffff0c0ccccc, 0x5555555544444444], 5498050715996441804, 281470681795788, 5497853134615874572, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound985 : excluded 0xffffffffcccccccc target 6 nodeState985 :=
  joinSelected (ps := []) (codes := (readCodes 48 0x1c77a01c77a069c1c769c1c7c3369c1c769c1c7c76866866c760870878238661c73c71c71cf7974dc4dc7977974dc4dc7977974dc4dc7971c729c1c72dc78f8232dcd17907907d17)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group984_1States : List Position := (readCodes 3 0xc42f41e41).map (stepNumber 0xffffffffcccccccc nodeState984)

end Rowsffffffffcccccccch11

end SixInput128114
