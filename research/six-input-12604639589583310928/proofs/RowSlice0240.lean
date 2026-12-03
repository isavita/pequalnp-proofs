import RowSlice0239

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState23 : Position := ([0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group23_0States : List Position := (readCodes 3 0x63352331).map (stepNumber 0xffffffffcccccccc nodeState23)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group23_0 : verifiedNodes 0xffffffffcccccccc target 5 group23_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1061], .cut 22 [133, 1120, 1094], .cut 23 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound23 : excluded 0xffffffffcccccccc target 6 nodeState23 :=
  joinSelected (ps := (group23_0States ++ [])) (codes := (readCodes 72 0x29c8749179172dc8241c79171c71d878f78f0001c778f1c71d778f9179079072dc0870873dc0000870870c70879178230870974e42dc0a32dc0e31c70a31c70a39178239170001e40dc7977972dc1c73c71c71cf79782b9177977877874dc78f08708f0872877972a30a3797)) (by decide) (by decide) (by decide +kernel) (verified_append group23_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group21_1States : List Position := (readCodes 16 0xa54954b63863a53953b43743a52952b42742342b32732a60).map (stepNumber 0xffffffffcccccccc nodeState21)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group21_1 : verifiedNodes 0xffffffffcccccccc target 6 group21_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [3141, 166, 1152], .cut 12 [133, 1120], .cut 1 [69, 166, 1152], .cut 12 [133], .cut 12 [133], .cut 12 [133, 1120], .cut 24 [133, 1120, 3207], .cut 25 [3141, 166, 1152], .cut 6 [133, 3174], .cut 6 [133, 3174, 1153], .cut 24 [3141, 166, 1152], .cut 25 [3141, 166, 1152], .cut 26 [3141, 166, 1152], .cut 22 [133, 1120], .cut 24 [3141, 166, 1152], .cut 25 [133, 1120, 3207]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound21 : excluded 0xffffffffcccccccc target 7 nodeState21 :=
  joinSelected (ps := ([nodeState22] ++ (group21_0States ++ ([nodeState23] ++ (group21_1States ++ []))))) (codes := (readCodes 225 0x864926d18d171c71c7d17926d178641c71c71e81c71c7b8f7a0b8fb8f1c71c71e87a07a0b8f823b8f000d17d17000823907b8fd1790700069c69c0871c708708769c0870001c70c7087823087000d17d17000823823087d170870000004970e4e3a0e30a31c71c70a3e3a0a30e41c71c70a38230a3000d17d170008238230a3d17d170000000000000001e44dc1c71c77973cf3c77971c71c74dc3cf1cf797d17797c7aa2b82bc7ad17d17797a2b7977971e8b874dcb8fb874dc1e84dc797b8fb8f7970870874dc28f08f4dc08708779728f2877970a3797c7a2ab2a3c7a0a30a37972ab7972dc1c71c700069c29c0001c71c72dc69c2dc2dc823917a7ad17917a7a8238232dcd17d17000b8f78f2dc00078f2dcb8fb8f0000000000000870872dc0002dc2dc0870870000004872dc0a32dca7a4b34a3a7a0a30a32dc4b32dc2dcba70dc000797797000ba7b972dc797797)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState22] from ⟨nodeBound22, True.intro⟩) (verified_append group21_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState23] from ⟨nodeBound23, True.intro⟩) (verified_append group21_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState24 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520670412, 3)

def group24_0States : List Position := (readCodes 3 0x353343051).map (stepNumber 0xffffffffcccccccc nodeState24)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group24_0 : verifiedNodes 0xffffffffcccccccc target 6 group24_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3174], .cut 1 [69, 166, 1152], .cut 12 [133]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound24 : excluded 0xffffffffcccccccc target 7 nodeState24 :=
  joinSelected (ps := (group24_0States ++ [])) (codes := (readCodes 81 0x8241c78231c71c77a01c77a082392782392769c0870870c7087927823087497e3a1c7e3a1c78239278239270000001c73c71c71cf79782b8237977974dc4dc79708708f087287797c7ac7a7971c729c1c72dc2dc8338232dc78f78f2dc0000872dc0874872dca7aa7a2dc0dc797ba77971c79261c7fa0d170a3)) (by decide) (by decide) (by decide +kernel) (verified_append group24_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState25 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group25_0States : List Position := (readCodes 2 0xb50750).map (stepNumber 0xffffffffcccccccc nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_0 : verifiedNodes 0xffffffffcccccccc target 6 group25_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 1120], .cut 1 [133, 1120, 1127]] (by decide +kernel)

def nodeState26 : Position := ([0x44444444, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 1145324612, 3435973836, 6148914690950186052, 0)

def group26_0States : List Position := (readCodes 3 0x41140230).map (stepNumber 0xffffffffcccccccc nodeState26)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group26_0 : verifiedNodes 0xffffffffcccccccc target 5 group26_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [2178, 1094], .cut 27 [1093, 1094], .cut 6 [5, 166, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound26 : excluded 0xffffffffcccccccc target 6 nodeState26 :=
  joinSelected (ps := (group26_0States ++ [])) (codes := (readCodes 75 0xd18823d18fa0e1cd18e1cd188231e6823927e1c087087d188230870871e4497d18797797f18823797797a237974dc4dc79708708f087287918918926d188232dc2dcc2378f78f2dc0000872dc0874870dc797ba77971c70a3907907000d17087000087807797d177974dcd172dc917917)) (by decide) (by decide) (by decide +kernel) (verified_append group26_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group25_1States : List Position := (readCodes 1 0xb60).map (stepNumber 0xffffffffcccccccc nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_1 : verifiedNodes 0xffffffffcccccccc target 6 group25_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 28 [2178, 1094]] (by decide +kernel)

def nodeState27 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group27_0States : List Position := (readCodes 2 0x42241).map (stepNumber 0xffffffffcccccccc nodeState27)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group27_0 : verifiedNodes 0xffffffffcccccccc target 5 group27_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [2115, 1157, 1127], .cut 21 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound27 : excluded 0xffffffffcccccccc target 6 nodeState27 :=
  joinSelected (ps := (group27_0States ++ [])) (codes := (readCodes 58 0x1c78231c78631c77a01c71d78231d81d892769c0870870c78230870879270971c729c1c72dc8232dc2dce2b78f78f1d80000872dc08768f1c73c71c71cf82382b823a231d80001d83d808708f0872877972dc917917a5c)) (by decide) (by decide) (by decide +kernel) (verified_append group27_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group25_2States : List Position := (readCodes 14 0xb51851b41741641541841441041b31631831431a21).map (stepNumber 0xffffffffcccccccc nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_2 : verifiedNodes 0xffffffffcccccccc target 6 group25_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 1120, 1127], .cut 6 [133, 1120, 1127], .cut 6 [133, 1120, 1127], .cut 6 [133, 1120, 1127], .cut 6 [133, 1120, 1127], .cut 6 [133, 1094], .cut 6 [133, 1094], .cut 6 [133, 1120, 1127], .cut 1 [1092, 1094], .cut 6 [3205, 1094], .cut 1 [3140, 1094], .cut 6 [133, 1120, 1127], .cut 19 [133, 1120, 1127], .cut 29 [129, 1120]] (by decide +kernel)

def nodeState28 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f0c0ccccc, 0x33333333cccccccc, 0x5555555544444444, 0x5555ffff4444cccc], 6149102338071383244, 281470681795788, 6148914690950186052, 1)

def group28_0States : List Position := (readCodes 2 0x63352).map (stepNumber 0xffffffffcccccccc nodeState28)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group28_0 : verifiedNodes 0xffffffffcccccccc target 5 group28_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 30 [3141, 1094], .cut 23 [133, 1094]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound28 : excluded 0xffffffffcccccccc target 6 nodeState28 :=
  joinSelected (ps := (group28_0States ++ [])) (codes := (readCodes 58 0x29c2dc8232dcc641c78231c78631d878f78f0001c778f1c71d782378f78f9272dc0870873dc0000870870c78230870879270970dc7977972dc1c73c71c71cf823797797a237877874dc78f08708f0872872dc917917a5c)) (by decide) (by decide) (by decide +kernel) (verified_append group28_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group25_3States : List Position := (readCodes 10 0x863b53853b43743742642542442a61).map (stepNumber 0xffffffffcccccccc nodeState25)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group25_3 : verifiedNodes 0xffffffffcccccccc target 6 group25_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [133, 1120, 1127], .cut 3 [67, 1094], .cut 4 [1091, 1094], .cut 3 [2115, 1094], .cut 4 [3139, 1094], .cut 6 [133, 1094], .cut 6 [133, 1120, 1127], .cut 29 [129, 1120], .cut 29 [129, 1120], .cut 26 [133, 1120, 1127]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
