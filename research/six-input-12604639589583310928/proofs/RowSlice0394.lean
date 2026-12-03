import RowSlice0393

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState927 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group927_0States : List Position := (readCodes 13 0x553b62762b52652761661561461760660560460).map (stepNumber 0xffffffffcccccccc nodeState927)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group927_0 : verifiedNodes 0xffffffffcccccccc target 6 group927_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [], .cut 36 [1056], .cut 8 [2053, 1088], .cut 36 [1056], .cut 3 [4, 2086, 1120], .cut 168 [1027], .cut 3 [2052, 2086, 1120], .cut 108 [2053, 1088], .cut 56 [2053, 1088], .cut 106 [5, 1088], .cut 1 [2053, 1088, 3141], .cut 106 [5, 1088], .cut 27 [5, 1088, 3141]] (by decide +kernel)

def nodeState928 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5050505040404040, 0x55ff55ff44cc44cc], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound928 : excluded 0xffffffffcccccccc target 6 nodeState928 :=
  joinSelected (ps := []) (codes := (readCodes 26 0xb2ea2c82369c69c8239271c71c7a2e4d84d8a6e087926797797b261d878f78f1d80a3b8fb8fd18)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group927_1States : List Position := (readCodes 12 0xb65765764664564464654454763663563463).map (stepNumber 0xffffffffcccccccc nodeState927)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group927_1 : verifiedNodes 0xffffffffcccccccc target 6 group927_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 46 [1056], .cut 27 [5, 1088], .cut 46 [1056], .cut 27 [5, 1088], .cut 64 [2053, 1088, 1093], .cut 64 [2053, 1088, 1093], .cut 93 [2053, 1088], .cut 36 [1056], .cut 93 [2053, 1088], .cut 211 [2053, 1088], .cut 1 [2051, 2086, 1120], .cut 56 [2053, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound927 : excluded 0xffffffffcccccccc target 7 nodeState927 :=
  joinSelected (ps := (group927_0States ++ ([nodeState928] ++ (group927_1States ++ [])))) (codes := (readCodes 96 0xb2ea6c000a6c823000823823000823a6c000a6c8649268248230008238239261c78640001c7a6e000a6e087000087087000087a6e000a6e4d80004d80879260870870000874d89264d80878230874d89274d84d88234d80879270870000004dc0009269267970007972dc0002dc78f00078f78f00078f2dc0002dc3ee0003eeb8f000b8fb8f000b8f3ee0003ee)) (by decide) (by decide) (by decide +kernel) (verified_append group927_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState928] from ⟨nodeBound928, True.intro⟩) (verified_append group927_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group913_6States : List Position := (readCodes 1 0xe52).map (stepNumber 0xffffffffcccccccc nodeState913)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group913_6 : verifiedNodes 0xffffffffcccccccc target 7 group913_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [2053, 1088]] (by decide +kernel)

def nodeState929 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group929_0States : List Position := (readCodes 15 0x563753653553453952552751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState929)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group929_0 : verifiedNodes 0xffffffffcccccccc target 6 group929_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 35 [2149], .cut 36 [1056, 3206], .cut 8 [2053, 1088], .cut 36 [1056, 1158], .cut 3 [4, 2086, 1120], .cut 34 [2053, 1088], .cut 3 [2052, 2086, 1120], .cut 34 [2053, 1088], .cut 1 [2053, 1088, 1093], .cut 106 [5, 1088], .cut 26 [2053, 1088], .cut 58 [5, 1088], .cut 26 [2053, 1088], .cut 55 [2053, 1088], .cut 27 [5, 1088, 1093]] (by decide +kernel)

def nodeState930 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5050505040404040, 0x5500550044004400], 5787213826776645696, 1085102592520621068, 6148914690950186052, 3)

def group930_0States : List Position := (readCodes 1 0x165).map (stepNumber 0xffffffffcccccccc nodeState930)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group930_0 : verifiedNodes 0xffffffffcccccccc target 5 group930_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [2053, 1088, 3141]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound930 : excluded 0xffffffffcccccccc target 6 nodeState930 :=
  joinSelected (ps := (group930_0States ++ [])) (codes := (readCodes 25 0x926b2e000926823a2b69c69c8239271c71c70874dc92e9264dc1d878f78f1d80a3b8fb8fd18)) (by decide) (by decide) (by decide +kernel) (verified_append group930_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group929_1States : List Position := (readCodes 8 0xb65765664464754654554454).map (stepNumber 0xffffffffcccccccc nodeState929)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group929_1 : verifiedNodes 0xffffffffcccccccc target 6 group929_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [2053, 1088], .cut 191 [1056, 3201], .cut 1 [2053, 1088], .cut 1 [2053, 1088, 3141], .cut 64 [2053, 1088, 3141], .cut 64 [2053, 1088, 3141], .cut 41 [2053, 1088], .cut 1 [3, 2086, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound929 : excluded 0xffffffffcccccccc target 7 nodeState929 :=
  joinSelected (ps := (group929_0States ++ ([nodeState930] ++ (group929_1States ++ [])))) (codes := (readCodes 90 0xb2e8649268248230008238239261c78640001c7823000823a2b000a2ba2b000a2b8230008234d80004d80879260870870000874d89264d808700008728f00028f28f00028f0870000870878230874d89274d84d88234d80879270870000007971d80001d878f00078f78f00078f1d80001d80a30000a3b8f000b8fb8f000b8f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group929_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState930] from ⟨nodeBound930, True.intro⟩) (verified_append group929_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def nodeState931 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030308080808, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x5555555544444444], 217020518598445064, 1085102592520621068, 3689348816173566088, 0)

def group931_0States : List Position := (readCodes 25 0x554b63a63963863b53753b43743732632532432731631531431730a30630230930530130430).map (stepNumber 0xffffffffcccccccc nodeState931)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group931_0 : verifiedNodes 0xffffffffcccccccc target 6 group931_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [2053, 1088, 4], .cut 24 [1061, 2086, 1120], .cut 24 [1061, 2086, 1120], .cut 25 [2053, 1088, 4], .cut 12 [2053, 1088], .cut 12 [2053, 1088], .cut 212 [2053, 1088], .cut 1 [65, 2086, 1120], .cut 6 [2053, 1088], .cut 150 [2053, 3136], .cut 6 [2053, 1088], .cut 6 [2053, 1088, 4], .cut 8 [2053, 1088], .cut 189 [1056], .cut 8 [2053, 1088], .cut 210 [2053, 1088], .cut 212 [2053, 1088], .cut 157 [3136, 1089], .cut 213 [2053], .cut 118 [2112, 1089], .cut 64 [2053, 1088], .cut 36 [1056, 2145], .cut 64 [2053, 1088, 4], .cut 64 [2053, 1088], .cut 59 [1056]] (by decide +kernel)

def group931_1States : List Position := (readCodes 7 0xb65865b64864754a54954).map (stepNumber 0xffffffffcccccccc nodeState931)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group931_1 : verifiedNodes 0xffffffffcccccccc target 6 group931_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 59 [1056], .cut 212 [2053, 1088], .cut 213 [2053], .cut 26 [2053, 1088, 4], .cut 59 [1056], .cut 64 [2053, 1088, 4], .cut 64 [2053, 1088, 4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound931 : excluded 0xffffffffcccccccc target 7 nodeState931 :=
  joinSelected (ps := (group931_0States ++ (group931_1States ++ []))) (codes := (readCodes 87 0x926926927bb09279279261c7000bb01c7000e3ae3a087926087087e3a087000926926087000087000927927000000923000e3ae3a000926926000e3ae3a0009269260000008230000004d87970007974dc0004dc4dc0004dc79700079778f00078f2dc0002dc2dc0002dc78f00078fb8f000b8f000000000000000000b8f000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group931_0 (verified_append group931_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def nodeState932 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x3f3f3f3f8c8c8c8c, 0x5555555544444444], 4557430890095742092, 1085102592520621068, 3689348816173566088, 1)

def group932_0States : List Position := (readCodes 11 0x652552452751651551451750650550450).map (stepNumber 0xffffffffcccccccc nodeState932)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group932_0 : verifiedNodes 0xffffffffcccccccc target 6 group932_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 26 [2053, 1088], .cut 24 [2053, 1088, 1159], .cut 35 [2117], .cut 24 [2053, 1088, 3207], .cut 207 [68], .cut 13 [2053, 1088], .cut 207 [2116], .cut 13 [2053, 1088], .cut 8 [2053, 1088], .cut 55 [2053, 1088], .cut 8 [2053, 1088]] (by decide +kernel)

def nodeState933 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333388888888, 0x3f003f008c008c00, 0x5555555544444444], 4539697695970855936, 71777214291247308, 4557430890095742092, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound933 : excluded 0xffffffffcccccccc target 6 nodeState933 :=
  joinSelected (ps := []) (codes := (readCodes 37 0xb2e926b2e9268248231c71c7823a2ba2b8234d80870874d808728fa6e0870874d84d8087926797797ba84dc78f2dc2dc78fb8f2ab2abb8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
