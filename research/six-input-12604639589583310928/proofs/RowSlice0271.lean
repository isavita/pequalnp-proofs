import RowSlice0270

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound228 : excluded 0xffffffffcccccccc target 7 nodeState228 :=
  joinSelected (ps := (group228_0States ++ [])) (codes := (readCodes 59 0x8241c78231c74980870870c7087927823087e3a1c7e3a1c78239278239278661c769c1c769c823a7a823e2b087a7a087000000a7aa7a0001c73c71c71cf82382b823a2308708f087287ba7000000ba7797000a7a000a7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group228_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group225_3States : List Position := (readCodes 13 0xb62862b52852b42742342642542842442042a32).map (stepNumber 0xffffffffcccccccc nodeState225)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group225_3 : verifiedNodes 0xffffffffcccccccc target 7 group225_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 3174], .cut 6 [133], .cut 6 [133], .cut 6 [133, 3174], .cut 7 [3236], .cut 6 [133], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 48 [133, 3174], .cut 48 [133, 3174]] (by decide +kernel)

def nodeState229 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group229_0States : List Position := (readCodes 6 0x273073363163371171).map (stepNumber 0xffffffffcccccccc nodeState229)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group229_0 : verifiedNodes 0xffffffffcccccccc target 6 group229_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 3174], .cut 36 [133, 3174], .cut 36 [133, 2209], .cut 26 [133, 1061], .cut 36 [133, 3174], .cut 36 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound229 : excluded 0xffffffffcccccccc target 7 nodeState229 :=
  joinSelected (ps := (group229_0States ++ [])) (codes := (readCodes 59 0x69c874823823c648241c78231c74d80870874d84d80870870c7087927823087a7a000a7a0000001c70001c78239278239278664dc7977974dc1c73c71c71cf79782b82379708708f087287797c7ac7a797000a7a000a7a1d8)) (by decide) (by decide) (by decide +kernel) (verified_append group229_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group225_4States : List Position := (readCodes 17 0xa65965b74a74974874b64a64964864b54754743643543443a72).map (stepNumber 0xffffffffcccccccc nodeState225)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group225_4 : verifiedNodes 0xffffffffcccccccc target 7 group225_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 3174], .cut 8 [133], .cut 9 [133], .cut 8 [133], .cut 9 [133], .cut 12 [133], .cut 1 [133, 102], .cut 1 [133, 98], .cut 24 [133, 3174], .cut 25 [133, 3174], .cut 1 [133, 2146], .cut 26 [133], .cut 36 [133], .cut 36 [133], .cut 26 [133], .cut 24 [133, 3174], .cut 25 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound225 : excluded 0xffffffffcccccccc target 8 nodeState225 :=
  joinSelected (ps := (group225_0States ++ ([nodeState226] ++ (group225_1States ++ ([nodeState227] ++ (group225_2States ++ ([nodeState228] ++ (group225_3States ++ ([nodeState229] ++ (group225_4States ++ [])))))))))) (codes := (readCodes 192 0x8649268248231c71c78239268238641c71c74d869c4980871c708708769c0874d81c70c7087823087000927927000823823087927087000e3ae3a0001c71c7000e3ae3a0001c71c70008238230009279270008238230009279270000008664dc1c71c77973cf3c77971c71c74dc3cf1cf797823797c7aa2b82bc7a823823797a2b7977970870874dc28f08f4dc08708779728f287797000797c7a000c7ac7a000c7a797000797a7a1c71c700069c69c0001c71c7a7a69c69c000823823a7ac33833a7a823823000c33c23000087087a7a497497a7a087087000497497000000000a7a000a7aa7a000a7a000000000a7aba7ba7000797797000ba7ba7a7a7977970001c71c70009269260001c71c7000926fa0000000d170000004b3000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group225_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState226] from ⟨nodeBound226, True.intro⟩) (verified_append group225_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState227] from ⟨nodeBound227, True.intro⟩) (verified_append group225_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState228] from ⟨nodeBound228, True.intro⟩) (verified_append group225_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState229] from ⟨nodeBound229, True.intro⟩) (verified_append group225_4 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro))))))))))

def nodeState230 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group230_0States : List Position := (readCodes 7 0xf51b51751f50b50750350).map (stepNumber 0xffffffffcccccccc nodeState230)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group230_0 : verifiedNodes 0xffffffffcccccccc target 7 group230_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [2148], .cut 0 [], .cut 16 [2148], .cut 0 [1061], .cut 1 [133], .cut 1 [133, 1094], .cut 1 [133, 1094]] (by decide +kernel)

def nodeState231 : Position := ([0xcccc, 0x44444444, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group231_0States : List Position := (readCodes 11 0xb31831721a21921521710a10910510110).map (stepNumber 0xffffffffcccccccc nodeState231)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group231_0 : verifiedNodes 0xffffffffcccccccc target 6 group231_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1094], .cut 34 [133, 1094], .cut 15 [5, 1094], .cut 15 [5, 1094], .cut 34 [133, 1094], .cut 0 [5, 1094], .cut 34 [133, 1094], .cut 34 [133, 1094], .cut 62 [133, 1094], .cut 8 [133, 1094], .cut 8 [133, 1094]] (by decide +kernel)

def nodeState232 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group232_0States : List Position := (readCodes 2 0x341140).map (stepNumber 0xffffffffcccccccc nodeState232)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group232_0 : verifiedNodes 0xffffffffcccccccc target 5 group232_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [1093, 1094], .cut 34 [133, 3173, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound232 : excluded 0xffffffffcccccccc target 6 nodeState232 :=
  joinSelected (ps := (group232_0States ++ [])) (codes := (readCodes 61 0xd18823d18fa01c71c7d17d18823d17d1792769c0870870c78230870879274d8d18797797f18823797797a23d17797797ba708708f087287918918926d18823a5ca5c4a3000d1791791708749708749785c797ba7797907907000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group232_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group231_1States : List Position := (readCodes 5 0xb61761b51751a41).map (stepNumber 0xffffffffcccccccc nodeState231)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group231_1 : verifiedNodes 0xffffffffcccccccc target 6 group231_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [133, 1094], .cut 35 [133], .cut 16 [100, 2085], .cut 72 [133, 1094], .cut 1 [133, 1094, 3143]] (by decide +kernel)

def nodeState233 : Position := ([0xcccc, 0x44444444, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def nodeState234 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 72057589751908488, 1145324612, 72057589756382412, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound234 : excluded 0xffffffffcccccccc target 5 nodeState234 :=
  joinSelected (ps := []) (codes := (readCodes 44 0x918823918fa04d80870874d88230870879239189171c71c78239179174a38170874d8087918797797b18f97797797a2308708f0872877974dc91779778f917907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound233 : excluded 0xffffffffcccccccc target 6 nodeState233 :=
  joinSelected (ps := ([nodeState234] ++ [])) (codes := (readCodes 42 0x918823918fa04d80870874d8823087087923918a1c918a5c823a5ca5ce2b087a5c087bbb918e1c918b1882382b823a2308708f087287797000917917a5c78f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState234] from ⟨nodeBound234, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group231_2States : List Position := (readCodes 7 0xa62962b52852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState231)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group231_2 : verifiedNodes 0xffffffffcccccccc target 6 group231_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 38, 1127], .cut 6 [133, 38, 1127], .cut 6 [133, 38, 1127], .cut 19 [133, 38, 1127], .cut 29 [129, 34], .cut 73 [133, 1094], .cut 15 [133, 38, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound231 : excluded 0xffffffffcccccccc target 7 nodeState231 :=
  joinSelected (ps := (group231_0States ++ ([nodeState232] ++ (group231_1States ++ ([nodeState233] ++ (group231_2States ++ [])))))) (codes := (readCodes 174 0x864d18d18823bb0823823d18d18864bb0fa04d8e1c4d8087d18087087e1c0874d8d184d8bab823823087927087087823087bab9279234dcd18d18797e1c797797d187974dce1cf18ba7823823797a2b797797823797ba7a2ba237970870874dc28f08f4dc08708779728f287a5c926918000d18918000926926a5cd18d18000823823a5cc33a5ca5c823a5c000c33c23000087087a5c497497a5c087087000497497a5cba785c000797797000ba7ba7a5c7977970000001c70000004b3d170870870004d84d8000087087d174d8c17000797797d174dcd17d177977970004dc4dcd17000d17000a5ca5c000000917d17a5c9171e6000907000d179070000000001e6d17d17)) (by decide) (by decide) (by decide +kernel) (verified_append group231_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState232] from ⟨nodeBound232, True.intro⟩) (verified_append group231_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState233] from ⟨nodeBound233, True.intro⟩) (verified_append group231_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

end Rowsffffffffcccccccch11

end SixInput128114
