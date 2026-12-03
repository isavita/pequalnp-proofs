import RowSlice0269

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound222 : excluded 0xffffffffcccccccc target 7 nodeState222 :=
  joinSelected (ps := (group222_0States ++ ([nodeState223] ++ (group222_1States ++ [])))) (codes := (readCodes 45 0x3cfa6cd17d17a6cd181c7d171c70000870870004980870870c7087d178230870004b34b30004f31c74b31c7823d17823d178664dc1c7797a7a000000a7a3f0b8fb8f3f0)) (by decide) (by decide) (by decide +kernel) (verified_append group222_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState223] from ⟨nodeBound223, True.intro⟩) (verified_append group222_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group211_5States : List Position := (readCodes 1 0xe62).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_5 : verifiedNodes 0xffffffffcccccccc target 7 group211_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 56 [133, 3174]] (by decide +kernel)

def nodeState224 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500550044004400, 0x5555555544444444], 6124988952853103616, 71777214291247308, 6148914690950186052, 3)

def group224_0States : List Position := (readCodes 2 0x261161).map (stepNumber 0xffffffffcccccccc nodeState224)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group224_0 : verifiedNodes 0xffffffffcccccccc target 6 group224_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 3174], .cut 3 [133, 2085, 3207]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound224 : excluded 0xffffffffcccccccc target 7 nodeState224 :=
  joinSelected (ps := (group224_0States ++ [])) (codes := (readCodes 43 0x3cfd181c7d171c7d17a2ba2bd174980870870c708728f28f087087d178230874f31c74b31c74b36bb6bb4b3823d17823d17866797a7a000000a7a1e8b8fb8f1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group224_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group211_6States : List Position := (readCodes 25 0xd65c65f64e64d64c64f54e54a54d54954c54f63e63d63c63f53e53a53d53953c53f43b43743).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_6 : verifiedNodes 0xffffffffcccccccc target 7 group211_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133], .cut 1 [133, 102], .cut 12 [133], .cut 24 [133, 3174], .cut 24 [133, 3174], .cut 24 [133, 3174], .cut 25 [133, 3174], .cut 25 [133, 3174], .cut 24 [133, 3174], .cut 26 [133, 3174], .cut 71 [3236], .cut 36 [133, 3174], .cut 71 [3236], .cut 24 [133, 3174], .cut 24 [133, 3174], .cut 24 [133, 3174], .cut 25 [133, 3174], .cut 25 [133, 3174], .cut 24 [133, 3174], .cut 26 [133, 3174], .cut 27 [133, 3174], .cut 22 [133], .cut 22 [133], .cut 64 [133, 3174], .cut 66 [133, 3174]] (by decide +kernel)

def group211_7States : List Position := (readCodes 2 0xf65e65).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_7 : verifiedNodes 0xffffffffcccccccc target 7 group211_7States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 64 [133, 3174], .cut 64 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound211 : excluded 0xffffffffcccccccc target 8 nodeState211 :=
  joinSelected (ps := (group211_0States ++ ([nodeState212] ++ (group211_1States ++ ([nodeState216] ++ (group211_2States ++ ([nodeState218] ++ (group211_3States ++ ([nodeState220] ++ (group211_4States ++ ([nodeState222] ++ (group211_5States ++ ([nodeState224] ++ (group211_6States ++ (group211_7States ++ []))))))))))))))) (codes := (readCodes 232 0x864926d18000d171c71c7000d17926d170008641c71c70004d869c4980000871c708700008769c0870004d81c70c7000087823087000000d17d17000000823823000087d170870004f4e3a4f30004b31c71c70004b3e3a4b30004f41c71c70004b3823823000000d17d170000008238230004b3d17d170000000008660004dc1c71c70007973cf3c70007971c71c70004dc3cf1cf000797d17797000c7aa2b82b000c7ad17d17000797a2b7970007970870870004dc28f08f0004dc08708700079728f2870007974b3797000c7a6bb6b3000c7a4b34b30007976bb797000a7a1c71c700000069c69c0000001c71c7000a7a69c69c000000823917000a7ad17917000a7a823823000000d17d17000000087087000a7a497497000a7a0870870000004974970000000004a3000a7a4b34a3000a7a000a7a0000004b34b3000a7aba77a7000000797797000000ba7b97000a7a7977970000000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group211_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState212] from ⟨nodeBound212, True.intro⟩) (verified_append group211_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState216] from ⟨nodeBound216, True.intro⟩) (verified_append group211_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState218] from ⟨nodeBound218, True.intro⟩) (verified_append group211_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState220] from ⟨nodeBound220, True.intro⟩) (verified_append group211_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState222] from ⟨nodeBound222, True.intro⟩) (verified_append group211_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 7 [nodeState224] from ⟨nodeBound224, True.intro⟩) (verified_append group211_6 (verified_append group211_7 (show verifiedNodes 0xffffffffcccccccc target 7 [] from True.intro)))))))))))))))

def nodeState225 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group225_0States : List Position := (readCodes 5 0x941541940540140).map (stepNumber 0xffffffffcccccccc nodeState225)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group225_0 : verifiedNodes 0xffffffffcccccccc target 7 group225_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 0 [1093], .cut 0 [1093], .cut 71 [3236], .cut 1 [133, 1126], .cut 71 [3236]] (by decide +kernel)

def nodeState226 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group226_0States : List Position := (readCodes 4 0x342042361360).map (stepNumber 0xffffffffcccccccc nodeState226)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group226_0 : verifiedNodes 0xffffffffcccccccc target 6 group226_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [3108, 2181], .cut 1 [133, 3174], .cut 6 [133, 1094], .cut 6 [133, 3174, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound226 : excluded 0xffffffffcccccccc target 7 nodeState226 :=
  joinSelected (ps := (group226_0States ++ [])) (codes := (readCodes 63 0x1c78231c78634980870870c7823087087927e3a1c7e3a1c78239278239278661c73c71c71cf823797797a2308708f087287797c7ac7a7971c769c1c769c823833823c23087497087497000a7aa7a000ba7797ba77971c7d171c7d18000000)) (by decide) (by decide) (by decide +kernel) (verified_append group226_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group225_1States : List Position := (readCodes 1 0x961).map (stepNumber 0xffffffffcccccccc nodeState225)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group225_1 : verifiedNodes 0xffffffffcccccccc target 7 group225_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [100, 3141]] (by decide +kernel)

def nodeState227 : Position := ([0xcccc, 0x44444444, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group227_0States : List Position := (readCodes 3 0x321121110).map (stepNumber 0xffffffffcccccccc nodeState227)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group227_0 : verifiedNodes 0xffffffffcccccccc target 6 group227_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 3174], .cut 34 [133, 3174], .cut 2 [2052, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound227 : excluded 0xffffffffcccccccc target 7 nodeState227 :=
  joinSelected (ps := (group227_0States ++ [])) (codes := (readCodes 76 0xd18d18823fa04d80870874d80879278230874f3fa0e3afa08239278239278664dc797797f9879782b82379708708f087287797c7a4f4797ba0ba0926fa0823833823c230874970874974e44e4a7a4f4ba7797ba77971c7d170874d80874d84b3797f977974dc000a7a000a7ab8fb8f0001e8)) (by decide) (by decide) (by decide +kernel) (verified_append group227_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group225_2States : List Position := (readCodes 3 0xb71a71971).map (stepNumber 0xffffffffcccccccc nodeState225)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group225_2 : verifiedNodes 0xffffffffcccccccc target 7 group225_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 36 [133, 3174], .cut 120 [133], .cut 120 [133]] (by decide +kernel)

def nodeState228 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group228_0States : List Position := (readCodes 7 0x53343043242142331131).map (stepNumber 0xffffffffcccccccc nodeState228)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group228_0 : verifiedNodes 0xffffffffcccccccc target 6 group228_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3236, 3174], .cut 7 [3236, 3174], .cut 9 [133, 2212], .cut 8 [133, 1157], .cut 53 [133], .cut 53 [133, 3174], .cut 6 [133, 100, 3207]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
