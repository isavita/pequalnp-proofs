import ElevenBranch60

namespace SixInput128114.RootEleven
open SynthesisBounds TableRestriction

def group0_9States : List Position := (readCodes 9 0xe52d52c52f42e42d42c42f32e32).map (stepNumber 0xffffffffffffffff nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_9 : verifiedNodes 0xffffffffffffffff target 9 group0_9States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 98 [], .cut 118 [], .cut 130 [], .cut 66 [], .cut 131 [], .cut 127 [], .cut 99 [], .cut 87 [], .cut 100 []] (by decide +kernel)

def nodeState176 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5555555555555555], 6124988953138320640, 71777214294589695, 6148914691236517205, 3)

def group176_0States : List Position := (readCodes 25 0xc53453f43e43d43c43d52952552f51751e51651d51551c51451f50750e50650d50550c50450).map (stepNumber 0xffffffffffffffff nodeState176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group176_0 : verifiedNodes 0xffffffffffffffff target 8 group176_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 111 [], .cut 34 [], .cut 55 [], .cut 84 [], .cut 76 [], .cut 84 [], .cut 111 [], .cut 34 [], .cut 111 [], .cut 34 [], .cut 62 [], .cut 84 [], .cut 8 [], .cut 84 [], .cut 59 [], .cut 34 [], .cut 121 [], .cut 121 [], .cut 27 [], .cut 82 [], .cut 79 [], .cut 79 [], .cut 21 [], .cut 12 [], .cut 34 []] (by decide +kernel)

def nodeState177 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5555555555555555, 0x5f0f5f0f5f0f5f0f], 6849798077877804815, 1085102592571150095, 6124988953138320640, 1)

def group177_0States : List Position := (readCodes 32 0xb53e53d53c53853f62b62762362e62662d62562c62862462f61761e61661d61561c61461f60760e60660d60560c60460).map (stepNumber 0xffffffffffffffff nodeState177)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group177_0 : verifiedNodes 0xffffffffffffffff target 7 group177_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 82 [], .cut 84 [], .cut 18 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 82 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 19 [], .cut 84 [], .cut 20 [], .cut 84 [], .cut 84 [], .cut 29 [], .cut 27 [], .cut 26 [], .cut 84 [], .cut 121 [], .cut 27 [], .cut 84 [], .cut 27 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 [], .cut 84 []] (by decide +kernel)

def group177_1States : List Position := (readCodes 24 0xf65765e65665d65565c65465f64764e64664d64564c64464f54e54d54c54f63b63763f53).map (stepNumber 0xffffffffffffffff nodeState177)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group177_1 : verifiedNodes 0xffffffffffffffff target 7 group177_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 34 [], .cut 34 [], .cut 34 [], .cut 84 [], .cut 79 [], .cut 84 [], .cut 79 [], .cut 43 [], .cut 84 [], .cut 22 [], .cut 79 [], .cut 43 [], .cut 84 [], .cut 22 [], .cut 79 [], .cut 84 [], .cut 84 [], .cut 29 [], .cut 84 [], .cut 26 [], .cut 84 [], .cut 29 [], .cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound177 : excluded 0xffffffffffffffff target 8 nodeState177 :=
  joinSelected (ps := (group177_0States ++ (group177_1States ++ []))) (codes := (readCodes 116 0x14500014500061a00034d00061a00061a0001450001450009270009270008230008230008230008230009270009270008641451450008231c71c50008231451450008641c714700000000000500000061a61a00020d14514500020d61a20d00000014514500000000000000045a00045a00045a00071500000000071500015600015600070d00070d00070d00070d000156000156000905000905000b0d000b0d000b0d000b0d000905000905)) (by decide) (by decide) (by decide +kernel) (verified_append group177_0 (verified_append group177_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group176_1States : List Position := (readCodes 6 0xc63f53753e53653d53).map (stepNumber 0xffffffffffffffff nodeState176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group176_1 : verifiedNodes 0xffffffffffffffff target 8 group176_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 12 [], .cut 84 [], .cut 111 [], .cut 34 [], .cut 82 []] (by decide +kernel)

def nodeState178 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5500550055005500, 0x5f5f5f5f5f5f5f5f], 6872316419617283935, 1085102592571150095, 6148914691236517205, 1)

def group178_0States : List Position := (readCodes 32 0xb65765f64b64e64d64c64864f54e54d54c54f63b63763f62b62e62662d62c62862462062f61e61d61c61f60e60d60c60).map (stepNumber 0xffffffffffffffff nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_0 : verifiedNodes 0xffffffffffffffff target 7 group178_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 84 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 3 [], .cut 26 [], .cut 84 [], .cut 84 [], .cut 29 [], .cut 26 [], .cut 29 [], .cut 84 [], .cut 27 [1026], .cut 82 [], .cut 84 [], .cut 84 [], .cut 34 [1088], .cut 79 [1025], .cut 79 [1025], .cut 34 [1088], .cut 84 [], .cut 43 [], .cut 29 [], .cut 29 [], .cut 84 [], .cut 79 [1025], .cut 84 [], .cut 84 []] (by decide +kernel)

def group178_1States : List Position := (readCodes 1 0xf65).map (stepNumber 0xffffffffffffffff nodeState178)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group178_1 : verifiedNodes 0xffffffffffffffff target 7 group178_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound178 : excluded 0xffffffffffffffff target 8 nodeState178 :=
  joinSelected (ps := (group178_0States ++ (group178_1States ++ []))) (codes := (readCodes 88 0x34d0000001451450008231c71c50008231451450000001c714700082361a61a000a2b69c61c000a2b61a61a00082369c69a00000000041600000014514500041a00034500041a14514500000000000000015614514500070dd3670d00070d145145000156d36155000166145145000905926905000905145145000166926d16)) (by decide) (by decide) (by decide +kernel) (verified_append group178_0 (verified_append group178_1 (show verifiedNodes 0xffffffffffffffff target 7 [] from True.intro)))

def group176_2States : List Position := (readCodes 2 0xe63d63).map (stepNumber 0xffffffffffffffff nodeState176)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group176_2 : verifiedNodes 0xffffffffffffffff target 8 group176_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 84 [], .cut 84 []] (by decide +kernel)

def nodeState179 : Position := ([0xffffffff, 0xffff0000ffff, 0xff00ff00ff00ff, 0xf0f0f0f0f0f0f0f, 0x3333333333333333, 0x5050505050505050, 0x5500550055005500], 5787213827046133840, 1085102592571150095, 6148914691236517205, 3)


end SixInput128114.RootEleven
