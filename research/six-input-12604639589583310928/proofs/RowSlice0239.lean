import RowSlice0238

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group14_2States : List Position := (readCodes 3 0x52342042).map (stepNumber 0xffffffffcccccccc nodeState14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group14_2 : verifiedNodes 0xffffffffcccccccc target 6 group14_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [2117, 166, 1152], .cut 6 [2117, 166, 1152], .cut 6 [2117, 166]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound14 : excluded 0xffffffffcccccccc target 7 nodeState14 :=
  joinSelected (ps := (group14_0States ++ ([nodeState15] ++ (group14_1States ++ ([nodeState16] ++ (group14_2States ++ [])))))) (codes := (readCodes 85 0x8241c78231c71c77a01c77a082392782392769c1c769c1c78239278239278661c73c71c71cf79782b8237977974dc4dc7977974dc4dc7971c729c1c72dc2dc8338232dc78f78f2dc0000002dc2dc0000dc797ba77971c70a31c70e30000000a30a30000001c769c1c769c0000000000000877974dc7974dc0002dc0002dc000)) (by decide) (by decide) (by decide +kernel) (verified_append group14_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState15] from ⟨nodeBound15, True.intro⟩) (verified_append group14_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState16] from ⟨nodeBound16, True.intro⟩) (verified_append group14_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState17 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def nodeState18 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group18_0States : List Position := (readCodes 2 0x342041).map (stepNumber 0xffffffffcccccccc nodeState18)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group18_0 : verifiedNodes 0xffffffffcccccccc target 5 group18_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [133, 3174], .cut 12 [133, 1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound18 : excluded 0xffffffffcccccccc target 6 nodeState18 :=
  joinSelected (ps := (group18_0States ++ [])) (codes := (readCodes 72 0x9181c79171c71c7b8f1c71d7b8f91790790769c0870870c70879178230870970e31c70a31c70a39178239170001e41c729c1c72dc917a7a9172dc78f78fb8f0000872dc08768f2dc6ab0a32dc1c73c71c71cf91782b917b17b87b871d8b8f08708f087287b972a30a3b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group18_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group17_0States : List Position := (readCodes 10 0xb40640840440040b30630830430a10).map (stepNumber 0xffffffffcccccccc nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_0 : verifiedNodes 0xffffffffcccccccc target 6 group17_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174, 1153], .cut 6 [3205, 3174], .cut 6 [3141, 166, 1152]] (by decide +kernel)

def nodeState19 : Position := ([0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group19_0States : List Position := (readCodes 3 0x63352331).map (stepNumber 0xffffffffcccccccc nodeState19)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group19_0 : verifiedNodes 0xffffffffcccccccc target 5 group19_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1061], .cut 22 [133, 1120, 1094], .cut 23 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound19 : excluded 0xffffffffcccccccc target 6 nodeState19 :=
  joinSelected (ps := (group19_0States ++ [])) (codes := (readCodes 72 0x29c8749179172dc8241c79171c71d878f78f0001c778f1c71d778f9179079072dc0870873dc0000870870c70879178230870974e42dc0a32dc0e31c70a31c70a39178239170001e40dc7977972dc1c73c71c71cf79782b9177977877874dc78f08708f0872877972a30a3797)) (by decide) (by decide) (by decide +kernel) (verified_append group19_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group17_1States : List Position := (readCodes 16 0xa54954b63863a53953b43743a52952b42742342b32732a60).map (stepNumber 0xffffffffcccccccc nodeState17)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group17_1 : verifiedNodes 0xffffffffcccccccc target 6 group17_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141, 166, 1152], .cut 12 [133, 1120], .cut 1 [69, 166, 1152], .cut 12 [133], .cut 12 [133], .cut 12 [133, 1120], .cut 24 [133, 1120, 3207], .cut 25 [3141, 166, 1152], .cut 6 [133, 3174], .cut 6 [133, 3174, 1153], .cut 24 [3141, 166, 1152], .cut 25 [3141, 166, 1152], .cut 26 [3141, 166, 1152], .cut 22 [133, 1120], .cut 24 [3141, 166, 1152], .cut 25 [133, 1120, 3207]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound17 : excluded 0xffffffffcccccccc target 7 nodeState17 :=
  joinSelected (ps := ([nodeState18] ++ (group17_0States ++ ([nodeState19] ++ (group17_1States ++ []))))) (codes := (readCodes 225 0x864926d18d171c71c7d17926d178641c71c71e81c71c7b8f7a0b8fb8f1c71c71e87a07a0b8f823b8f000d17d17000823907b8fd1790700069c69c0871c708708769c0870001c70c7087823087000d17d17000823823087d170870000004970e4e3a0e30a31c71c70a3e3a0a30e41c71c70a38230a3000d17d170008238230a3d17d170000000000000001e44dc1c71c77973cf3c77971c71c74dc3cf1cf797d17797c7aa2b82bc7ad17d17797a2b7977971e8b874dcb8fb874dc1e84dc797b8fb8f7970870874dc28f08f4dc08708779728f2877970a3797c7a2ab2a3c7a0a30a37972ab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc823917a7ad17917a7a8238232dcd17d17000b8f78f2dc00078f2dcb8fb8f0000000000000870872dc0002dc2dc0870870000004872dc0a32dca7a4b34a3a7a0a30a32dc4b32dc2dcba70dc000797797000ba7b972dc797797)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState18] from ⟨nodeBound18, True.intro⟩) (verified_append group17_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState19] from ⟨nodeBound19, True.intro⟩) (verified_append group17_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState20 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group20_0States : List Position := (readCodes 5 0x353343051150050).map (stepNumber 0xffffffffcccccccc nodeState20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group20_0 : verifiedNodes 0xffffffffcccccccc target 6 group20_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133], .cut 1 [3141, 1126], .cut 6 [133, 3174], .cut 1 [69, 166, 1152], .cut 12 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound20 : excluded 0xffffffffcccccccc target 7 nodeState20 :=
  joinSelected (ps := (group20_0States ++ [])) (codes := (readCodes 84 0x8241c78231c71c77a01c77a082392782392769c0870870c7087927823087497e3a1c7e3a1c78239278239270000001c73c71c71cf79782b8237977974dc4dc79708708f087287797c7ac7a7971c729c1c72dc2dc8338232dc78f78f2dc0000872dc0874872dca7aa7a2dc0dc797ba77971c79261c7fa0d17b8f0000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group20_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group2_1States : List Position := (readCodes 9 0x740e40640d40540c40840440040).map (stepNumber 0xffffffffcccccccc nodeState2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group2_1 : verifiedNodes 0xffffffffcccccccc target 7 group2_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133], .cut 12 [133], .cut 13 [3141], .cut 13 [3141], .cut 1 [1093], .cut 13 [3141], .cut 12 [2181], .cut 13 [3141], .cut 1 [3141]] (by decide +kernel)

def nodeState21 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520670412, 3)

def nodeState22 : Position := ([0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group22_0States : List Position := (readCodes 2 0x342041).map (stepNumber 0xffffffffcccccccc nodeState22)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group22_0 : verifiedNodes 0xffffffffcccccccc target 5 group22_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 21 [133, 3174], .cut 12 [133, 1157]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound22 : excluded 0xffffffffcccccccc target 6 nodeState22 :=
  joinSelected (ps := (group22_0States ++ [])) (codes := (readCodes 72 0x9181c79171c71c7b8f1c71d7b8f91790790769c0870870c70879178230870970e31c70a31c70a39178239170001e41c729c1c72dc917a7a9172dc78f78fb8f0000872dc08768f2dc6ab0a32dc1c73c71c71cf91782b917b17b87b871d8b8f08708f087287b972a30a3b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group22_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group21_0States : List Position := (readCodes 10 0xb40640840440040b30630830430a10).map (stepNumber 0xffffffffcccccccc nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_0 : verifiedNodes 0xffffffffcccccccc target 6 group21_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [3141, 166, 1152], .cut 6 [133, 3174], .cut 6 [133, 3174], .cut 6 [133, 3174, 1153], .cut 6 [3205, 3174], .cut 6 [3141, 166, 1152]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
