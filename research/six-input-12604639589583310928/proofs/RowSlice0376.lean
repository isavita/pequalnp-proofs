import RowSlice0375

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group776_2States : List Position := (readCodes 5 0xf40b40e40a40d40).map (stepNumber 0xffffffffcccccccc nodeState776)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group776_2 : verifiedNodes 0xffffffffcccccccc target 8 group776_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [], .cut 62 [], .cut 62 [], .cut 26 [], .cut 62 []] (by decide +kernel)

def nodeState819 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 3689348815028241476, 1145324612, 3689348813882916864, 1)

def nodeState820 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 52428, 3435973836, 281470681795788, 0)

def group820_0States : List Position := (readCodes 13 0x840b30730330a30930530130830b20720b10710).map (stepNumber 0xffffffffcccccccc nodeState820)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group820_0 : verifiedNodes 0xffffffffcccccccc target 6 group820_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [5, 1088], .cut 1 [2181, 38, 1120], .cut 2 [5, 1088], .cut 1 [3205, 38, 1120], .cut 3 [5, 1088], .cut 4 [5, 1088], .cut 5 [5, 1088], .cut 4 [5, 1088], .cut 3 [133, 38, 1120], .cut 3 [5, 1088], .cut 3 [133, 38, 1120], .cut 3 [5, 1088], .cut 6 [5, 1088]] (by decide +kernel)

def nodeState821 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333344444444, 0x5555555544444444], 1085102592520670412, 52428, 1085102592520621068, 1)

def group821_0States : List Position := (readCodes 1 0x41).map (stepNumber 0xffffffffcccccccc nodeState821)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group821_0 : verifiedNodes 0xffffffffcccccccc target 5 group821_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound821 : excluded 0xffffffffcccccccc target 6 nodeState821 :=
  joinSelected (ps := (group821_0States ++ [])) (codes := (readCodes 81 0x1c71c7823863e3a926e3a926823927823927e3a0870879268230870879274974dc7977974dc4dc7977974dc7974dc4dc79708708f0872872dc9369262dc2dc8338232dc78f78f2dc0000872dc0874870dc797ba77970e4d17d17fa00a3d17d178239079070e4d170870e4087807797d177972e4d170e4917917)) (by decide) (by decide) (by decide +kernel) (verified_append group821_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group820_1States : List Position := (readCodes 25 0x551b31831721a21921521b60760360a60960560160860b50750350a50950550150850b40a40).map (stepNumber 0xffffffffcccccccc nodeState820)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group820_1 : verifiedNodes 0xffffffffcccccccc target 6 group820_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 38, 1120], .cut 6 [5, 1088], .cut 34 [5, 1088], .cut 15 [5, 1088], .cut 0 [1061], .cut 15 [5, 1088], .cut 15 [5, 1088], .cut 34 [], .cut 34 [133], .cut 34 [5, 1088], .cut 34 [5, 1088], .cut 15 [5, 1088], .cut 37 [1061], .cut 15 [5, 1088], .cut 15 [5, 1088], .cut 33 [5, 1088], .cut 62 [133], .cut 33 [5, 1088], .cut 7 [3236, 38, 1120], .cut 7 [3236, 38, 1120], .cut 0 [5, 1088], .cut 2 [5, 1088], .cut 8 [133, 38, 1120], .cut 11 [133, 38, 1120], .cut 1 [133, 1094]] (by decide +kernel)

def group820_2States : List Position := (readCodes 3 0x761561751).map (stepNumber 0xffffffffcccccccc nodeState820)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group820_2 : verifiedNodes 0xffffffffcccccccc target 6 group820_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133], .cut 36 [133, 3265, 1120], .cut 72 [133, 1089]] (by decide +kernel)

def nodeState822 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group822_0States : List Position := (readCodes 1 0x331).map (stepNumber 0xffffffffcccccccc nodeState822)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group822_0 : verifiedNodes 0xffffffffcccccccc target 5 group822_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3236, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound822 : excluded 0xffffffffcccccccc target 6 nodeState822 :=
  joinSelected (ps := (group822_0States ++ [])) (codes := (readCodes 42 0x1c71c78238634d80870874d84d80870874d8926a3a926f2e823a7a823e2b087fab087bbb926ba7926b2682382b823a2308708f087287797000917917a7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group822_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group820_3States : List Position := (readCodes 4 0x852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState820)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group820_3 : verifiedNodes 0xffffffffcccccccc target 6 group820_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 38, 1120], .cut 6 [133, 38, 1120], .cut 6 [133, 38, 1120], .cut 60 [5, 1088]] (by decide +kernel)

def nodeState823 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333000044440000, 0x3333333344444444, 0x5555555544444444], 3689292520891875328, 281470681795788, 3689348815028241476, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound823 : excluded 0xffffffffcccccccc target 6 nodeState823 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x1c71c7823863d26926936926c234d80870874d84d80870874d80874974970874dc7977974dc4dc7977974dc4dc7977974dc08708f087287917917d174e478f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group820_4States : List Position := (readCodes 2 0xa62962).map (stepNumber 0xffffffffcccccccc nodeState820)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group820_4 : verifiedNodes 0xffffffffcccccccc target 6 group820_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 73 [133], .cut 15 [133, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound820 : excluded 0xffffffffcccccccc target 7 nodeState820 :=
  joinSelected (ps := (group820_0States ++ ([nodeState821] ++ (group820_1States ++ (group820_2States ++ ([nodeState822] ++ (group820_3States ++ ([nodeState823] ++ (group820_4States ++ []))))))))) (codes := (readCodes 231 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d84dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f287a7a926926000d36936000926926a7ad36d26000823823a7ac33833a7a823823000c33c23000087087a7a497497a7a087087000497497a7aba7ba7000797797000ba7ba7a7a7977974f40004f4d17926d17d17000d174f4926fa04f40004b3d17823d17d17000d174f4823823d170870874f48668664f4087087d17866c17000797797d17ba7d17d17797797000ba7ba7d17000d17000a7aa7a00000091700000000000092692600000000000092692600000000000082382300000000000082382300008708700049749700008708700049749700000000000079779700000000000079779700000078f000000907)) (by decide) (by decide) (by decide +kernel) (verified_append group820_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState821] from ⟨nodeBound821, True.intro⟩) (verified_append group820_1 (verified_append group820_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState822] from ⟨nodeBound822, True.intro⟩) (verified_append group820_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState823] from ⟨nodeBound823, True.intro⟩) (verified_append group820_4 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))))))

def group819_0States : List Position := (readCodes 9 0xd30c30f20e20d20c20f10e10d10).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_0 : verifiedNodes 0xffffffffcccccccc target 7 group819_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [5, 1088], .cut 0 [5, 1088], .cut 2 [5, 1088], .cut 8 [5, 1088], .cut 9 [5, 1088], .cut 136 [], .cut 11 [5, 1088], .cut 12 [5, 1088], .cut 28 [1056]] (by decide +kernel)

def nodeState824 : Position := ([0xc0c0c0c0, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 3233857728, 3435973836, 1085102592520621068, 2)

def group824_0States : List Position := (readCodes 25 0xa60960560160860b50750350a50950550150850940540b30a30930830b20a20920820b10710).map (stepNumber 0xffffffffcccccccc nodeState824)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group824_0 : verifiedNodes 0xffffffffcccccccc target 6 group824_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 1 [69, 38, 1120], .cut 6 [133, 38, 1120], .cut 13 [5, 1088], .cut 13 [5, 1088], .cut 6 [3205, 38, 1120], .cut 8 [5, 1088], .cut 68 [5, 1088], .cut 69 [5, 1088], .cut 8 [5, 1088], .cut 65 [5, 1088], .cut 1 [1093, 38, 1120], .cut 26 [5, 1088], .cut 12 [1061], .cut 12 [1061], .cut 27 [2053, 1088], .cut 27 [2053, 1088], .cut 26 [], .cut 26 [2117], .cut 26 [5, 1088], .cut 26 [5, 1088], .cut 27 [2053, 1088], .cut 17 [1056], .cut 27 [2053, 1088], .cut 27 [2053, 1088]] (by decide +kernel)

def group824_1States : List Position := (readCodes 14 0x761a61961561751a51951551151b41741b60760360).map (stepNumber 0xffffffffcccccccc nodeState824)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group824_1 : verifiedNodes 0xffffffffcccccccc target 6 group824_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [1056], .cut 18 [2117, 1089], .cut 18 [1056], .cut 12 [5, 1088], .cut 12 [5, 1088], .cut 1 [2117, 1094], .cut 1 [2117, 1094], .cut 16 [2084, 37], .cut 35 [2117, 1094], .cut 1 [2117], .cut 36 [2117, 3265, 1120], .cut 36 [2117, 3265, 1120], .cut 35 [2117, 1094], .cut 72 [2117, 1089]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
