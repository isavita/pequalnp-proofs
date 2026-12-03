import RowSlice0369

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState783 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound783 : excluded 0xffffffffcccccccc target 6 nodeState783 :=
  joinSelected (ps := []) (codes := (readCodes 60 0x8641c71c77979267977971c71c78649261cf79708708782386608f823087087797866797c7a7977974dca2b4dc4dc797797c7aa2b82b78f8237871d87977871d88231d878f79778f90f7979070a38239070a379779790f82390f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group782_1States : List Position := (readCodes 4 0xb64864a54654).map (stepNumber 0xffffffffcccccccc nodeState782)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group782_1 : verifiedNodes 0xffffffffcccccccc target 6 group782_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 [5, 1152], .cut 16 [4, 1120, 1124], .cut 79 [5, 1152], .cut 77 [1125]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound782 : excluded 0xffffffffcccccccc target 7 nodeState782 :=
  joinSelected (ps := (group782_0States ++ ([nodeState783] ++ (group782_1States ++ [])))) (codes := (readCodes 135 0x8649268248231c71c78239268238641c71c70001c71c7797b2e7977971c71c7000b2e1cf7978237970000000000008238237970007974d8e3a4980871c7087087e3a0874d81c70c708782308786692786686682382308792708700000008f4dc1c71c7000b2e3cf0001c71c74dcb2e4dc4dc8234dcc7aa2b82bc7a8238234dca2b4dc0007977974dc0004dc4dc7977970000000000000870874dc0004dc4dc087087000000a6678f0007871d87977871d80001d878f79778f3f07977970a30000a30a37977973f00003f0)) (by decide) (by decide) (by decide +kernel) (verified_append group782_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState783] from ⟨nodeBound783, True.intro⟩) (verified_append group782_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group777_3States : List Position := (readCodes 14 0xe62d62c62862f52e52a52d52952c52f42e42a42d42).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_3 : verifiedNodes 0xffffffffcccccccc target 7 group777_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [4], .cut 8 [5, 1152], .cut 8 [5, 1152], .cut 80 [4], .cut 1 [5, 1152], .cut 1 [5, 1152], .cut 1 [5, 1152], .cut 40 [5, 1152], .cut 40 [5, 1152], .cut 1 [5, 1152], .cut 41 [5, 1152], .cut 41 [5, 1152], .cut 163 [5], .cut 56 [5, 1152]] (by decide +kernel)

def nodeState784 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group784_0States : List Position := (readCodes 20 0x563753553a62662962462a52652252952452b32832751551a50650950450).map (stepNumber 0xffffffffcccccccc nodeState784)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group784_0 : verifiedNodes 0xffffffffcccccccc target 6 group784_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1152], .cut 9 [2051, 36], .cut 112 [1125], .cut 112 [1125, 3108], .cut 34 [5, 1152], .cut 34 [5, 1152], .cut 26 [67, 3108], .cut 26 [3139, 3108], .cut 8 [5, 1152], .cut 1 [3075, 1060], .cut 1 [], .cut 1 [5, 1152], .cut 1 [3075], .cut 41 [5, 1152], .cut 1 [3075, 1060], .cut 41 [5, 1152], .cut 1 [2051, 3108], .cut 58 [2053, 1152], .cut 77 [1125], .cut 27 [2053, 1152, 1093]] (by decide +kernel)

def nodeState785 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound785 : excluded 0xffffffffcccccccc target 6 nodeState785 :=
  joinSelected (ps := []) (codes := (readCodes 25 0x1c71cf7971c7823797a2b7978231c79261c70871c73c71c749c1c778f1c71d71c79261c70a3)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group784_1States : List Position := (readCodes 4 0xb65765754554).map (stepNumber 0xffffffffcccccccc nodeState784)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group784_1 : verifiedNodes 0xffffffffcccccccc target 6 group784_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1120, 3140], .cut 1 [5, 1152, 3141], .cut 41 [5, 1152], .cut 1 [3, 38, 1184]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound784 : excluded 0xffffffffcccccccc target 7 nodeState784 :=
  joinSelected (ps := (group784_0States ++ ([nodeState785] ++ (group784_1States ++ [])))) (codes := (readCodes 135 0x1cf8649268248231c71c78239268238641c71c7823000823a2b797797a2b000a2b8237977974d80004980871c70870870000874d81c70c708700008728f79728728f00008f0877970870878230878669278668668238230879270874dc1c71c70000003c70001c71c74dc0004dc4dc7977970000000000007977974dc0004dc4dc8234dcc7aa2ba2bc7a8238234dca2b4dc0000870874dcbab4dc4dc087087000baba661d80001d878f79778f78f0007871d87977870a37977970000002a30007977970a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group784_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState785] from ⟨nodeBound785, True.intro⟩) (verified_append group784_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group777_4States : List Position := (readCodes 4 0x943c43843f62).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_4 : verifiedNodes 0xffffffffcccccccc target 7 group777_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 80 [4], .cut 26 [67], .cut 198 [4], .cut 55 []] (by decide +kernel)

def nodeState786 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0xfff0fff4ccc4ccc, 0x3333333300000000, 0x5555555544444444], 1152657618809670860, 71777215432115404, 1085102592520621068, 1)

def group786_0States : List Position := (readCodes 4 0x65353243352).map (stepNumber 0xffffffffcccccccc nodeState786)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group786_0 : verifiedNodes 0xffffffffcccccccc target 6 group786_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 69 [3139], .cut 55 [], .cut 26 [3139], .cut 1 [5, 1152]] (by decide +kernel)

def nodeState787 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xccc0ccc4ccc4ccc, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126095305428172, 1152657618809670860, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound787 : excluded 0xffffffffcccccccc target 6 nodeState787 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c78231c7824087823087866823a2b823a2b823797797a2b3e078f78f3e09079070a3823)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound786 : excluded 0xffffffffcccccccc target 7 nodeState786 :=
  joinSelected (ps := (group786_0States ++ ([nodeState787] ++ []))) (codes := (readCodes 41 0x8241c78231c71c7b2e1c7b2e8230008230004980870870c7087866823087bab1c769c1c7b2e823a2b823a2b0000870000003e078f78f3e03f00a30a33f0)) (by decide) (by decide) (by decide +kernel) (verified_append group786_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState787] from ⟨nodeBound787, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group777_5States : List Position := (readCodes 1 0xa43).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_5 : verifiedNodes 0xffffffffcccccccc target 7 group777_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 55 []] (by decide +kernel)

def nodeState788 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf000f040c040c0, 0xff00ff00cc00cc, 0xff00ff44cc44cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 67555026289049792, 71777215432115404, 1085102592520621068, 2)

def group788_0States : List Position := (readCodes 4 0x354342232032).map (stepNumber 0xffffffffcccccccc nodeState788)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group788_0 : verifiedNodes 0xffffffffcccccccc target 6 group788_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2115, 38, 1184], .cut 69 [], .cut 26 [67], .cut 68 [2051, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound788 : excluded 0xffffffffcccccccc target 7 nodeState788 :=
  joinSelected (ps := (group788_0States ++ [])) (codes := (readCodes 43 0x8241c78231c7a2e1c7bab1c78239278239271c769c1c7b2e823a2b823a2b0001c7b2e1c7b2e9278239278230870007970007970002dc78f78f2dc0a31e81e80a3)) (by decide) (by decide) (by decide +kernel) (verified_append group788_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group777_6States : List Position := (readCodes 25 0xe64d64c64f54e54d54c54f63b63e63a63d63963c63863f53b53e53a53d53953c53853f43b43).map (stepNumber 0xffffffffcccccccc nodeState777)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group777_6 : verifiedNodes 0xffffffffcccccccc target 7 group777_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [3139], .cut 68 [2051], .cut 1 [], .cut 1 [5, 1152], .cut 1 [5, 1152], .cut 1 [5, 1152], .cut 40 [5, 1152], .cut 40 [5, 1152], .cut 1 [], .cut 1 [5, 1152], .cut 41 [5], .cut 163 [5], .cut 1 [1027], .cut 163 [5], .cut 1 [2051], .cut 56 [5, 1152], .cut 41 [3077], .cut 9 [2051], .cut 24 [5, 1152], .cut 24 [5, 1152], .cut 25 [5, 1152], .cut 24 [5, 1152], .cut 26 [5, 1152], .cut 27 [2053, 1152], .cut 106 [1125]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
