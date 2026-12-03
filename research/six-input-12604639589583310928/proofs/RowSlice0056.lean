import RowSlice0055

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
def nodeState85 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0x555005004440040, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040], 384213686878994496, 1152641060636983488, 6148909171917209664, 0)

def group85_0States : List Position := (readCodes 25 0x953853b43a43943843732a32632932532132432731a31631231931531131431730630530430).map (stepNumber 0xfffff0f0ccccc0c0 nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group85_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [5], .cut 2 [], .cut 11 [2053], .cut 2 [], .cut 13 [100], .cut 7 [1025], .cut 7 [1025], .cut 29 [], .cut 13 [2148], .cut 13 [2148], .cut 5 [1], .cut 5 [1], .cut 1 [2], .cut 10 [], .cut 10 [], .cut 10 [2], .cut 1 [2050], .cut 13 [1091, 32], .cut 10 [], .cut 1 [1], .cut 13 [1091], .cut 13 [2115], .cut 1 [2049], .cut 1 [], .cut 1 [1058, 32]] (by decide +kernel)

def group85_1States : List Position := (readCodes 4 0xb63763b53a53).map (stepNumber 0xfffff0f0ccccc0c0 nodeState85)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group85_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group85_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1058, 32], .cut 1 [], .cut 18 [], .cut 10 [3074]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound85 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState85 :=
  joinSelected (ps := (group85_0States ++ (group85_1States ++ []))) (codes := (readCodes 75 0xc74b2eb2e9273cf3cf927b2e927c743cf3cf0000001c7000927927000c74c74000927927000c74c740004974970004d84d80004974970004d84d84dc0007970000007970000000004dc0004dc78f00078f00000000000000000078f00078fb8f000b8f4b30004b34b30004b3b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group85_0 (verified_append group85_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

def group77_4States : List Position := (readCodes 11 0xf65e65d65c65f64b64e64a64d64964c64).map (stepNumber 0xfffff0f0ccccc0c0 nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_4 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group77_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 12 [], .cut 12 [1091], .cut 12 [], .cut 38 [], .cut 18 [], .cut 18 [], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058], .cut 1 [1058]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound77 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState77 :=
  joinSelected (ps := (group77_0States ++ (group77_1States ++ ([nodeState78] ++ (group77_2States ++ ([nodeState81] ++ (group77_3States ++ ([nodeState85] ++ (group77_4States ++ []))))))))) (codes := (readCodes 160 0xc749269260009271c71c7000927926926000c741c71c70000001c71c70000003cf3cf0000001c71c70000003cf3cf0000009279270000000000000000009279270000000000000004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c76927927000c76c33c33000497927497000000000fbb0004dc1c71c70000003cf3cf0000001c71c70004dc3cf3cf0004dc9274dc000c7ae3bc7a000c7a9279270004dce3b4dc0000000007970000004974970004dc0004dc00078f00078f0001d80001d80001d80001d800078f00078f000b8f000b8f0001e80001e80001e80001e8000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group77_0 (verified_append group77_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState78] from ⟨nodeBound78, True.intro⟩) (verified_append group77_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState81] from ⟨nodeBound81, True.intro⟩) (verified_append group77_3 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState85] from ⟨nodeBound85, True.intro⟩) (verified_append group77_4 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro)))))))))

def group0_8States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_8 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_8States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 [], .cut 10 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 5 [], .cut 12 [], .cut 13 []] (by decide +kernel)

def nodeState86 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5555505044444040], 6124983455294963712, 71777149866737856, 6148909171917209664, 3)

def group86_0States : List Position := (readCodes 25 0xc53453f43e43d43c43d52952552f51751e51651d51551c51451f50750e50650d50550c50450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group86_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 11 [3075], .cut 1 [1028], .cut 2 [3074], .cut 11 [], .cut 18 [], .cut 1 [3076], .cut 2 [3074], .cut 4 [], .cut 4 [3075], .cut 30 [], .cut 38 [], .cut 4 [], .cut 0 [3075], .cut 28 [], .cut 23 [], .cut 1 [1026], .cut 12 [], .cut 5 [], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 10 [], .cut 10 [3074]] (by decide +kernel)

def nodeState87 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040, 0x5f0f50004c0c4000], 6849781520459907072, 1085086035421691904, 6124983455294963712, 1)

def group87_0States : List Position := (readCodes 25 0x565465764664564464b63763b53853b62762362662562862462761661561461760660560460).map (stepNumber 0xfffff0f0ccccc0c0 nodeState87)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group87_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group87_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [69], .cut 2 [], .cut 11 [2117], .cut 2 [], .cut 5 [2], .cut 7 [], .cut 5 [2050], .cut 7 [], .cut 1 [34], .cut 5 [1025], .cut 10 [1026], .cut 1 [2082], .cut 10 [3074], .cut 10 [3074], .cut 12 [2115], .cut 14 [3074, 1026], .cut 18 [], .cut 10 [3074], .cut 18 [], .cut 1 [], .cut 1 [3074, 1026], .cut 1 [], .cut 1 [3074, 1026], .cut 14 [3074], .cut 1 [1025]] (by decide +kernel)

def group87_1States : List Position := (readCodes 2 0x765665).map (stepNumber 0xfffff0f0ccccc0c0 nodeState87)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group87_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group87_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [2115], .cut 1 [2049]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound87 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState87 :=
  joinSelected (ps := (group87_0States ++ (group87_1States ++ []))) (codes := (readCodes 87 0x1c70001c769c0003cf69c00069c1c70001c7927000927c33000c33c33000c33927000927c749269269271c71c7927926926c741c71c700000049700069c69cfbb1c71c7fbb69c69c0001c71c70000000004dc0004dc4dc0007970000007971d80001d878f00078f78f00078f1d80001d81e80001e8b8f000b8fb8f000b8f1e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group87_0 (verified_append group87_1 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro)))

def group86_1States : List Position := (readCodes 6 0xc63f53753e53653d53).map (stepNumber 0xfffff0f0ccccc0c0 nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group86_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 18 [], .cut 10 [], .cut 38 [], .cut 18 [], .cut 18 [], .cut 14 [3074]] (by decide +kernel)

def nodeState88 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5500500044004000, 0x5f5f50504c4c4040], 6872299862198337600, 1085086035421691904, 6148909171917209664, 1)

def group88_0States : List Position := (readCodes 11 0xb65765b64864b63763b62662862462062).map (stepNumber 0xfffff0f0ccccc0c0 nodeState88)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group88_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 6 group88_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [3075], .cut 13 [3075], .cut 5 [1025], .cut 13 [3075], .cut 15 [3074], .cut 1 [3073, 3107], .cut 22 [], .cut 1 [3074, 1058], .cut 22 [], .cut 5 [2049], .cut 15 [2]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound88 : excluded 0xfffff0f0ccccc0c0 target 7 nodeState88 :=
  joinSelected (ps := (group88_0States ++ [])) (codes := (readCodes 66 0x3cf0009269269271c71c79279269260001c71c7927e3a927e3b69c69ce3be3ae3a92769c69c0000004980001c71c749c0003c749c1c71c70000000001d81c71c778fd3678f78f1c71c71d8d361d71e81c71c7b8f926b8fb8f1c71c71e8926926)) (by decide) (by decide) (by decide +kernel) (verified_append group88_0 (show verifiedNodes 0xfffff0f0ccccc0c0 target 6 [] from True.intro))

def group86_2States : List Position := (readCodes 19 0xf65b65765f64e64d64c64f54754e54654d54554c54454f63763e63d63).map (stepNumber 0xfffff0f0ccccc0c0 nodeState86)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group86_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group86_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [], .cut 15 [3074], .cut 18 [], .cut 18 [], .cut 1 [], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 1 [3074], .cut 5 [], .cut 1 [2], .cut 5 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound86 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState86 :=
  joinSelected (ps := (group86_0States ++ ([nodeState87] ++ (group86_1States ++ ([nodeState88] ++ (group86_2States ++ [])))))) (codes := (readCodes 120 0x3cf000c749269260009271c71c7000927926926000c741c71c7000927000927000e3b000e3b000e3b000e3b0009270009270004d80004980004971c71c70004970004970004d81c71c7000497000497000fbb000fbb000fbb000fbb000497000497000497c33497000c76927927000c76c33c330004979274970000000007970001d80001d800078f00078f00078f00078f0001d80001d80001e80001e8000b8f000b8f000b8f000b8f0001e80001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group86_0 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState87] from ⟨nodeBound87, True.intro⟩) (verified_append group86_1 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState88] from ⟨nodeBound88, True.intro⟩) (verified_append group86_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
