import RowSlice0053

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfffff0f0ccccc0c0h10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound73 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState73 :=
  joinSelected (ps := (group73_0States ++ (group73_1States ++ (group73_2States ++ ([nodeState74] ++ (group73_3States ++ [])))))) (codes := (readCodes 212 0xc749269260009271c71c7000927926926000c741c71c70004d869c4980004971c71c700049769c4970004d81c71c7000497c33497000c76927927000c76c33c330004979274970000001c71c700000069c69c0000001c71c700000069c69c000000927927000000e3be3b000000927927000000e3be3b000000497497000000fbbfbb000000497497000000fbbfbb0000001c71c7000ba73cf3c7000ba71c71c70000003cf1cf000ba7927927000000e3be3b000000927927000ba7e3bb27000ba7497497000000fbbfbb000000497497000ba7fbbba70000000007970001d81c71c700000069c69c0000001c71c70001d869c1d70001d89271d8000000c33c330000009279270001d8c331d800000000048700000000078f000000ba7ba70001d80001d80006bb0006bb000b8f000b8f000b8f000b8f0006bb0006bb)) (by decide) (by decide) (by decide +kernel) (verified_append group73_0 (verified_append group73_1 (verified_append group73_2 (verified_append (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [nodeState74] from ⟨nodeBound74, True.intro⟩) (verified_append group73_3 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))))

def group0_5States : List Position := (readCodes 12 0xc51f41e41a41d41941c41d31931531f21e21).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_5 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [], .cut 5 [], .cut 7 [], .cut 7 [], .cut 7 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 1 [], .cut 0 []] (by decide +kernel)

def nodeState75 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555505044444040, 0x5555f0f04444c0c0], 6149085780972454080, 264913582866624, 6148909171917209664, 1)

def group75_0States : List Position := (readCodes 25 0xd52c52f42e42d42c42f32e32d32c32f61b61761f51b51e51651f60760e60660d60560c60460).map (stepNumber 0xfffff0f0ccccc0c0 nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group75_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [], .cut 30 [], .cut 2 [], .cut 2 [1027], .cut 8 [], .cut 8 [1028], .cut 2 [], .cut 2 [1027], .cut 0 [], .cut 0 [], .cut 30 [], .cut 0 [], .cut 1 [3075], .cut 30 [], .cut 0 [], .cut 5 [1026], .cut 30 [], .cut 5 [1026], .cut 10 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 5 [1026], .cut 12 [3076]] (by decide +kernel)

def group75_1States : List Position := (readCodes 25 0x663d63563c63463f53753e53d53553c53f43e43d43c43f62762e62662d62562c62462f52e52).map (stepNumber 0xfffff0f0ccccc0c0 nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group75_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [1028], .cut 38 [], .cut 13 [], .cut 5 [1026], .cut 12 [], .cut 12 [3076], .cut 13 [], .cut 13 [1028], .cut 12 [], .cut 30 [], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 14 [1027], .cut 30 [], .cut 30 [], .cut 15 [1027], .cut 30 [], .cut 30 [], .cut 1 [1], .cut 14 [1027], .cut 7 [], .cut 7 [1025], .cut 1 [2049]] (by decide +kernel)

def group75_2States : List Position := (readCodes 18 0xf65b65765f64764e64664d64564c64464f54e54d54c54f63763e63).map (stepNumber 0xfffff0f0ccccc0c0 nodeState75)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group75_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group75_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [1027], .cut 7 [], .cut 30 [], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [], .cut 1 [1027], .cut 1 [1027], .cut 1 [1027], .cut 1 [2051], .cut 0 [], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound75 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState75 :=
  joinSelected (ps := (group75_0States ++ (group75_1States ++ (group75_2States ++ [])))) (codes := (readCodes 176 0x69c000c74000c74000927000927000927000927000c74000c74000c749269260009271c71c7000927926926000c741c71c70004d80004d80004970004970004970004970004d80004d80004d80004d80004971c71c70004970004970004d81c71c7000497c33497000c76927927000c76c33c330004979274970004dc0004dc0007970007970007970007970004dc0004dc0004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb6970000000001d80000001c71c700078f00078f0004f40004f4000b8f000b8f000b8f000b8f0004f40004f4)) (by decide) (by decide) (by decide +kernel) (verified_append group75_0 (verified_append group75_1 (verified_append group75_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))

def group0_6States : List Position := (readCodes 1 0xe51).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_6 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 []] (by decide +kernel)

def nodeState76 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0x3333303000000000, 0x5555000044440000, 0x5555505044444040], 6148820867389587456, 264913582866624, 6148909171917209664, 3)

def group76_0States : List Position := (readCodes 25 0xe52652d52552c52452f42e42d42c42f32e32d32c32d51951551f50750e50650d50550c50450).map (stepNumber 0xfffff0f0ccccc0c0 nodeState76)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group76_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group76_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [], .cut 30 [], .cut 2 [], .cut 2 [3075], .cut 26 [], .cut 30 [], .cut 2 [], .cut 2 [3075], .cut 1 [1027], .cut 30 [], .cut 0 [], .cut 5 [3074], .cut 30 [], .cut 5 [3074], .cut 10 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 5 [], .cut 5 [3074], .cut 18 [], .cut 30 [], .cut 5 [], .cut 5 [3074]] (by decide +kernel)

def group76_1States : List Position := (readCodes 25 0x454f63763e63d63563c63f53753e53653d53553c53453f43e43d43c43f62e62d62c62f52752).map (stepNumber 0xfffff0f0ccccc0c0 nodeState76)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group76_1 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group76_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [], .cut 30 [], .cut 5 [3074], .cut 12 [1028], .cut 13 [3076], .cut 23 [], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [1], .cut 14 [3075], .cut 7 [], .cut 30 [], .cut 1 [2049], .cut 15 [3075], .cut 7 [], .cut 7 [3073], .cut 14 [3075], .cut 30 [], .cut 30 [], .cut 15 [3075], .cut 30 [], .cut 30 [], .cut 1 []] (by decide +kernel)

def group76_2States : List Position := (readCodes 14 0xf65b65765f64e64d64c64f54754e54654d54554c54).map (stepNumber 0xfffff0f0ccccc0c0 nodeState76)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group76_2 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group76_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 1 [3075], .cut 0 [], .cut 1 [3], .cut 0 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound76 : excluded 0xfffff0f0ccccc0c0 target 8 nodeState76 :=
  joinSelected (ps := (group76_0States ++ (group76_1States ++ (group76_2States ++ [])))) (codes := (readCodes 168 0x69c000c749269260009271c71c7000927926926000c741c71c7000927000927000c33000c33000c33000c330009270009270004d80004d80004971c71c70004970004970004d81c71c70004d80004d80004970004970004970004970004d80004d8000497c33497000c76927927000c76c33c330004979274970004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf0004dc0004dc0007970007970007970007970004dc0004dc000797927797000c7ae3bc7a000c7a927927000797e3b7970007974974970004dcfbb4dc0004dc497497000797fbb69700000000078f000b8f000b8f0004b30004b30004b30004b3000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group76_0 (verified_append group76_1 (verified_append group76_2 (show verifiedNodes 0xfffff0f0ccccc0c0 target 7 [] from True.intro))))

def group0_7States : List Position := (readCodes 1 0xc32).map (stepNumber 0xfffff0f0ccccc0c0 nodeState0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group0_7 : verifiedNodes 0xfffff0f0ccccc0c0 target 8 group0_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 5 []] (by decide +kernel)

def nodeState77 : Position := ([0xccccc0c0, 0xf0f00000c0c0, 0xff00f000cc00c0, 0xf0f00000c0c0000, 0xfff00f00ccc00c0, 0x3333303000000000, 0x5555505044444040], 1152641060636983488, 71777149866737856, 1085086035421691904, 1)

def group77_0States : List Position := (readCodes 25 0xd52c52f42b42742f32b32e32632f41741e41641d41541c41441f40740e40640d40540c40440).map (stepNumber 0xfffff0f0ccccc0c0 nodeState77)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group77_0 : verifiedNodes 0xfffff0f0ccccc0c0 target 7 group77_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 11 [], .cut 25 [], .cut 1 [1060], .cut 2 [1058], .cut 11 [], .cut 11 [1091], .cut 1 [3108], .cut 2 [1058], .cut 1 [98], .cut 5 [], .cut 7 [], .cut 7 [2113], .cut 1 [3170], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 5 [], .cut 10 [], .cut 10 [], .cut 1 [3106], .cut 10 [], .cut 10 [], .cut 1 [1058], .cut 1 [1058]] (by decide +kernel)

def group77_1States : List Position := (readCodes 16 0xc63f53e53d53c53f43b43743f62e62a62d62962c62f52e52).map (stepNumber 0xfffff0f0ccccc0c0 nodeState77)

end Rowsfffff0f0ccccc0c0h10

end SixInput128114
