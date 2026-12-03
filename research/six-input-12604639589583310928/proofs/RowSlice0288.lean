import RowSlice0287

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState328 : Position := ([0xcccccccc, 0x33330000cc00, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x5555555544444444], 56294136400896, 281470681795788, 3689348817305521152, 0)

def group328_0States : List Position := (readCodes 15 0x841b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState328)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group328_0 : verifiedNodes 0xffffffffcccccccc target 6 group328_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [2149, 1088, 6], .cut 48 [1061, 2182, 1120], .cut 3 [2181, 2182, 1120], .cut 1 [36, 2182, 1120], .cut 109 [2149, 1088], .cut 144 [3205, 1094], .cut 1 [36, 2182, 1120], .cut 9 [2179, 1092], .cut 69 [36], .cut 9 [2179, 1092], .cut 19 [2149, 1088, 6], .cut 48 [3169, 2182, 1120], .cut 19 [2149, 1088, 6], .cut 48 [3169, 2182, 1120], .cut 6 [2149, 1088]] (by decide +kernel)

def nodeState329 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f3f3f0c0ccc0c, 0x33333333cc00cc00, 0x5555555544444444], 1085155575237233676, 56294136400896, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound329 : excluded 0xffffffffcccccccc target 6 nodeState329 :=
  joinSelected (ps := []) (codes := (readCodes 61 0x3cf1c73cf1c73cf1c73cf1c7823927823d3769c1c728f1c782328f28f9230871c73cf1c73cf82382b797797ba7c7ac7aba786628f86628f1c729c1c71d71d82dc2dc1d878f78f2dc1d828f2dc28f68f2dc1d81d82dc1e8b0fb0f1e8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group328_1States : List Position := (readCodes 14 0xa62962752a52952552b61a61961861b51751b41a41).map (stepNumber 0xffffffffcccccccc nodeState328)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group328_1 : verifiedNodes 0xffffffffcccccccc target 6 group328_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2149, 1088, 6], .cut 6 [2149, 1088], .cut 43 [2149, 1088], .cut 145 [2181, 1094], .cut 33 [2149, 1088], .cut 15 [2149, 1088], .cut 15 [2149, 1088], .cut 33 [2149, 1088], .cut 131 [1061, 3077], .cut 131 [1061, 3077], .cut 109 [2149, 1088], .cut 43 [2149, 1088], .cut 141 [1061, 5], .cut 15 [2149, 1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound328 : excluded 0xffffffffcccccccc target 7 nodeState328 :=
  joinSelected (ps := (group328_0States ++ ([nodeState329] ++ (group328_1States ++ [])))) (codes := (readCodes 147 0xc743cf3cfc331c71c7c333cf3cfc741c71c74d869c4980871c708708769c0874d81c70c7087c3308728fd3728f28fc3328f087d37087c7a1c71c7ba73cf3cfba71c71c7c7a3cf3cfba7c33ba7c7ae3bc7ac7ac33797ba7e3b797ba7087087c7a28f28fc7a087087ba728f28f1d81c71c700069c69c0001c71c71d869c1d71d80001d8000c33c33000000c230003cf3cf0001c71c70003cf3cf0001c71c700000082300028f28f00008708700028f28f000087087000000000000ba7ba7000000000000ba7ba700000078f0a30000a3b0f000b0fb0f000b0f0a30000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group328_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState329] from ⟨nodeBound329, True.intro⟩) (verified_append group328_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group327_2States : List Position := (readCodes 2 0xe41d41).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_2 : verifiedNodes 0xffffffffcccccccc target 7 group327_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 131 [1061], .cut 132 [1059]] (by decide +kernel)

def nodeState330 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x33330000cc000000, 0x33333333cc00cc00, 0x5555555544444444], 3689292523169120256, 281470681795788, 3689348817305521152, 3)

def group330_0States : List Position := (readCodes 25 0xa64964864b54754743643543443742642542442a61961941541740a40640240940540140440).map (stepNumber 0xffffffffcccccccc nodeState330)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group330_0 : verifiedNodes 0xffffffffcccccccc target 6 group330_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 48 [2149, 1088, 3078], .cut 48 [2149, 1088], .cut 48 [2149, 1088], .cut 48 [2149, 1088, 3078], .cut 8 [133, 1094], .cut 8 [133, 1094], .cut 43 [2149, 1088], .cut 1 [3108, 2182, 1120], .cut 145 [1061, 1190], .cut 131 [1061], .cut 141 [1061, 3077], .cut 15 [2149, 1088, 3078], .cut 1 [3108, 2182, 1120], .cut 146 [1061, 3077], .cut 48 [2149, 1088], .cut 48 [2149, 1088, 3078], .cut 147 [2149, 1088], .cut 13 [2149, 1088], .cut 148 [1061], .cut 13 [2149, 1088], .cut 43 [2149, 1088], .cut 144 [133, 1094], .cut 34 [2149, 1088], .cut 141 [1061], .cut 45 [2149, 1088]] (by decide +kernel)

def group330_1States : List Position := (readCodes 1 0xb64).map (stepNumber 0xffffffffcccccccc nodeState330)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group330_1 : verifiedNodes 0xffffffffcccccccc target 6 group330_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [2149, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound330 : excluded 0xffffffffcccccccc target 7 nodeState330 :=
  joinSelected (ps := (group330_0States ++ (group330_1States ++ []))) (codes := (readCodes 138 0x8643cf3cf8231c71c78233cf3cf8641c71c700069c69c0001c71c700069c69c0001c71c7000000c334d869c4980871c708708769c0874d81c70c708782308728f92728f28f82328f087927087087000087c76000c76c76000c76087000087c7a1c71c7ba73cf3cfba71c71c7c7a3cf3cfba7823823c7aa2b82bc7a823823ba7a2ba23ba7000ba7c7a000c7ac7a000c7aba7000ba7ba7087087c7a28f28fc7a087087ba728f28f1d81c71c700069c69c0001c71c71d869c1d700000078fb0f000b0f000000000000000000b0f000b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group330_0 (verified_append group330_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group327_3States : List Position := (readCodes 16 0xf52e52d52c52f42e42d42c42f32e32d32c32f51e51d51c51).map (stepNumber 0xffffffffcccccccc nodeState327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group327_3 : verifiedNodes 0xffffffffcccccccc target 7 group327_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [2149, 1088], .cut 141 [1061], .cut 15 [2149, 1088], .cut 34 [2149, 1088], .cut 8 [1061], .cut 8 [1061], .cut 8 [1061], .cut 50 [1061], .cut 1 [2149, 1088], .cut 8 [1061], .cut 40 [2149, 1088], .cut 1 [2149, 1088], .cut 41 [1061], .cut 56 [1061], .cut 41 [1061], .cut 41 [1061]] (by decide +kernel)

def nodeState331 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c00, 0xf0f0f0f0c0c0c0c, 0x33333333cc00cc00, 0x5555555544444444], 217020518665030656, 1085102592520621068, 3689348817305521152, 0)

def group331_0States : List Position := (readCodes 24 0xb63a63963863b53753b43743732632532432731631531431730a30630230930530130430).map (stepNumber 0xffffffffcccccccc nodeState331)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group331_0 : verifiedNodes 0xffffffffcccccccc target 6 group331_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 25 [2149, 1088, 4], .cut 24 [1061, 2182, 1120], .cut 24 [1061, 2182, 1120], .cut 25 [2149, 1088, 4], .cut 8 [2117, 1094], .cut 8 [2117, 1094], .cut 149 [2149, 1088], .cut 1 [65, 2182, 1120], .cut 6 [2149, 1088], .cut 150 [2149, 3136], .cut 6 [2149, 1088], .cut 6 [2149, 1088, 4], .cut 1 [65, 2182, 1120], .cut 8 [1061, 3], .cut 24 [2083, 2182, 1120], .cut 25 [2149, 1088, 4], .cut 149 [2149, 1088], .cut 151 [3141, 1094], .cut 149 [2149, 1088], .cut 8 [2117, 1094], .cut 26 [2149, 1088], .cut 129 [1061], .cut 46 [2149, 1088], .cut 26 [2149, 1088]] (by decide +kernel)

def nodeState332 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c00, 0xf0f0f0f0c0c0c0c, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 4557430891161111564, 1085102592520621068, 3689348817305521152, 1)

def nodeState333 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3c3c3c3cc00cc00c, 0x5555555544444444], 4340410372496080908, 217020518665030656, 4557430891161111564, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound333 : excluded 0xffffffffcccccccc target 5 nodeState333 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x3cf1c73cf1c769c1c769c1c708708728f28f4dc4dc7977971d878f78f1d8b8fb0f907907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound332 : excluded 0xffffffffcccccccc target 6 nodeState332 :=
  joinSelected (ps := ([nodeState333] ++ [])) (codes := (readCodes 22 0x3cf1c73cf1c769c1c769c1c7087000927c7a7977971d878f78f1d8b8fb0f907907)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState333] from ⟨nodeBound333, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def nodeState334 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x30303030c000c00, 0x33333333cc00cc00, 0x3f3f3f3fcc0ccc0c, 0x5555555544444444], 4557430891161111564, 1085102592520621068, 3689348817305521152, 1)

def nodeState335 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x33333333cc00cc00, 0x3c3c3c3cc00cc00c, 0x5555555544444444], 4340410372496080908, 217020518665030656, 4557430891161111564, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound335 : excluded 0xffffffffcccccccc target 5 nodeState335 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x2cf0870870c73cf1c73cf1c728f08728f08708728f08728f08768f087487087a0f0871e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
