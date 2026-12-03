import RowSlice0056

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def group0_9States : List Position := (readCodes 5 0xc53f43e43d43c43).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_9 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 14 []] (by decide +kernel)

def nodeState89 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040, 0x5f5f50504c4c4040], 6872299862198337600, 1085086035421691904, 6148909171917209664, 1)

def group89_0States : List Position := (readCodes 25 0x362e62662d62562c62862462062f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xfffff0f0ccccc0c0 nodeState89)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group89_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group89_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 22 [], .cut 2 [], .cut 2 [1025], .cut 8 [], .cut 8 [1026], .cut 2 [], .cut 2 [1025], .cut 1 [3], .cut 0 [1026], .cut 7 [], .cut 7 [2049], .cut 1 [2051], .cut 0 [1026], .cut 7 [], .cut 30 [], .cut 13 [], .cut 13 [], .cut 22 [], .cut 5 [1025], .cut 12 [], .cut 12 [2112], .cut 13 [], .cut 13 [1026], .cut 12 []] (by decide +kernel)

def group89_1States : List Position := (readCodes 22 0xe64664d64564c64864464064f54e54d54c54f63b63763f53b53e53653f62b62762).map (stepNumber 0xfffff0f0ccccc0c0 nodeState89)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group89_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group89_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [], .cut 22 [], .cut 22 [], .cut 15 [], .cut 15 [], .cut 22 [], .cut 22 [], .cut 1 [3073], .cut 22 [], .cut 22 [], .cut 1 [1025], .cut 1 [1025], .cut 1 [1025], .cut 1 [1025], .cut 1 [], .cut 1 [], .cut 1 [1025], .cut 1 [1025], .cut 1 [1025], .cut 1 [1025], .cut 1 [], .cut 1 [1025]] (by decide +kernel)

def nodeState90 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x4c4c40404c4c4040, 0x5555505044444040], 5497839890014683200, 3689345502463131648, 6872299862198337600, 3)

def group90_0States : List Position := (readCodes 22 0xf54e54d54c54f43e43d43c43f42e42d42c42f41e41d41c41f40740e40d40540c40).map (stepNumber 0xfffff0f0ccccc0c0 nodeState90)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group90_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group90_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 2 [], .cut 2 [1025], .cut 8 [1026, 3074], .cut 2 [], .cut 2 [1025], .cut 0 [1026, 3074], .cut 7 [2049], .cut 0 [1026, 3074], .cut 30 [3073], .cut 5 [1025], .cut 22 [], .cut 5 [1025], .cut 22 [], .cut 1 [1025], .cut 1 [1025], .cut 1 [1025], .cut 22 [], .cut 1 [1025], .cut 1 [1025], .cut 15 [], .cut 1 [1025]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound90 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState90 :=
  joinSelected (ps := (group90_0States ++ [])) (codes := (readCodes 80 0xc7469c1c70009279261c700092769c69c000c74926926000c76c334d8000497927497000497c33497000c76927927000c7a927927000797e3b797000797927797000c7ae3bc7a0001d89271d800078fc3378f00078f92778f0001d8c331d80001e6000907000b8f927907000b8f000b8f0001e69271e6)) (by decide) (by decide) (by decide +kernel) (verified_append group90_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group89_2States : List Position := (readCodes 6 0xf65b65765f64b64764).map (stepNumber 0xfffff0f0ccccc0c0 nodeState89)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group89_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group89_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1025], .cut 22 [], .cut 1 [1025], .cut 1 [2049], .cut 15 [], .cut 15 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound89 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState89 :=
  joinSelected (ps := (group89_0States ++ (group89_1States ++ ([nodeState90] ++ (group89_2States ++ []))))) (codes := (readCodes 96 0x1c7000000000000000927000927000927000927000000000000000c74e3ac3400092769c69c000927e3a927000c7469c69c0000000004d800000069c69c0004970004970000000000000007970007970007970007970000000000000001d80001d800078f00078f00078f00078f0001d80001d80001e80001e8000b8f000b8f000b8f000b8f0001e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group89_0 (verified_append group89_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState90] from ⟨nodeBound90, True.intro⟩) (verified_append group89_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro)))))

def group0_10States : List Position := (readCodes 1 0xe53).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_10 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_10States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 []] (by decide +kernel)

def nodeState91 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 5787213826776645696, 1085086035421691904, 6148909171917209664, 3)

def group91_0States : List Position := (readCodes 1 0x450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState91)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group91_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group91_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 []] (by decide +kernel)

def nodeState92 : Position := ([0x40404040, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 1077952576, 3435970752, 5787213826776645696, 0)

def nodeState93 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00004c4c4040, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 1085086036499644480, 1077952576, 1085086035421691904, 1)

def group93_0States : List Position := (readCodes 1 0x253).map (stepNumber 0xfffff0f0ccccc0c0 nodeState93)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group93_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 5 group93_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound93 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState93 :=
  joinSelected (ps := (group93_0States ++ [])) (codes := (readCodes 78 0x4d7c3469c92769cc3349792749749849869c4d84970004974d84d8927c334d849c7977974dc4976974974dc797c7a9277974d8797797ba71d878f78f1d848748778f49778fc3392778f1d878f78f1d87877871d878f69c4b369c1e84977bb4971e81e6b8fb8f4d81e8797ba7797ba778f1e878f4b3)) (by decide) (by decide) (by decide +kernel) (verified_append group93_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro))

def nodeState94 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303040404040, 0x5050505040404040, 0x5555505044444040], 3689345503541084224, 1077952576, 3689345502463131648, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound94 : excluded 0xfffff0f0ccccc0c0 target 6 nodeState94 :=
  joinSelected (ps := []) (codes := (readCodes 74 0x926c3469c92769cc33927927c3349869c4d8fbb4d8927c334d849c7977974dc4dc7977974dc4dc7977974dc7974dc4d87971d878f78f1d81d878f78f1d81d878f78f1d83dc7877871d878f69c9079071e81e89079071e8b8f9079071e69074b34d8907b0790790790fd07907907917)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xfffff0f0ccccc0c0 target 5 [] from True.intro)

def group92_0States : List Position := (readCodes 4 0x261161370360).map (stepNumber 0xfffff0f0ccccc0c0 nodeState92)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group92_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group92_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 14 [3076], .cut 14 [3076], .cut 2 [3073], .cut 26 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound92 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState92 :=
  joinSelected (ps := ([nodeState93] ++ ([nodeState94] ++ (group92_0States ++ [])))) (codes := (readCodes 70 0x926c3469c92769cc33927927c3349869c4d8fbb4d8927c334d849c7977974dc4dc7977974dc797c7a9277977974dc4d87971d878f78f1d81d878f78f1d878fc3392778f3dc7877871d878f69c4b369c1e81e80000000000000000007974dc7974dc78f1d878f1d8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState93] from ⟨nodeBound93, True.intro⟩) (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [nodeState94] from ⟨nodeBound94, True.intro⟩) (verified_append group92_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))))

def group91_1States : List Position := (readCodes 3 0x650d50550).map (stepNumber 0xfffff0f0ccccc0c0 nodeState91)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group91_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group91_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [], .cut 2 [3073], .cut 26 []] (by decide +kernel)

def nodeState95 : Position := ([0x8c8c8080, 0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5050505040404040, 0x5555505044444040], 2358018176, 3435970752, 5787213826776645696, 2)

def nodeState96 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330308c8c8080, 0x5050505040404040, 0x5555505044444040], 3689345504821149824, 2358018176, 3689345502463131648, 1)

def nodeState97 : Position := ([0xc0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x333330308c8c8080, 0x5050505040404040, 0x5555505044444040], 49344, 3435970752, 264913582866624, 0)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
