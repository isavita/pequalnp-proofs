import RowSlice0268

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group216_0States : List Position := (readCodes 3 0x561b60760).map (stepNumber 0xffffffffcccccccc nodeState216)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group216_0 : verifiedNodes 0xffffffffcccccccc target 6 group216_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 2 [3141, 3109], .cut 34 [3141, 3238], .cut 45 [133, 3174]] (by decide +kernel)

def nodeState217 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5500ff004400cc00, 0x5555555544444444], 6125175869829860352, 71777214291247308, 6149102338071383244, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound217 : excluded 0xffffffffcccccccc target 6 nodeState217 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x3cf1c73cf1c79181c79171c7917a2ba2b9174980870870c708728f28f0870879178230874e31c74a31c74a36ab6ab4a34a39178239178667971d878f78f1d8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group216_1States : List Position := (readCodes 18 0xb65765664464663463753553a43943662462752552a42942b32732).map (stepNumber 0xffffffffcccccccc nodeState216)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group216_1 : verifiedNodes 0xffffffffcccccccc target 6 group216_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [133, 1061], .cut 1 [133, 102, 1094], .cut 24 [133, 3174, 1094], .cut 25 [133, 3174, 1094], .cut 71 [3236, 2085], .cut 71 [3236, 2085], .cut 36 [133, 3174], .cut 36 [133, 3174], .cut 24 [133, 3174, 1094], .cut 25 [133, 3174, 1094], .cut 27 [133, 3174, 3142], .cut 22 [133, 1061], .cut 6 [133, 35, 3207], .cut 6 [133, 2083, 3207], .cut 48 [133, 3174], .cut 48 [133, 3174], .cut 1 [133, 2085, 3207], .cut 15 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound216 : excluded 0xffffffffcccccccc target 7 nodeState216 :=
  joinSelected (ps := (group216_0States ++ ([nodeState217] ++ (group216_1States ++ [])))) (codes := (readCodes 165 0x69cc74a7a874917000917917a7a917c74000c648649268249171c71c79179269178641c71c74d8a7a4d8087000087087a7a0874d80004d84d80004d80871c70870870000874d81c70c70878230870009179170008238230879170874f4a7a4e44a30004a34a3a7a4a34f40004f44f40004f44a31c71c74a30004a34f41c71c74a38234a30009179170008238234a39179170000008664dc0004dc797a7a7977970007974dca7a4dc4dc1c71c77973cf3c77971c71c74dc3cf1cf797917797c7aa2b82bc7a917917797a2b7977970870874dc28f08f4dc08708779728f2877974a3797c7a6ab6a3c7a4a34a37976ab7970000001d8)) (by decide) (by decide) (by decide +kernel) (verified_append group216_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState217] from ⟨nodeBound217, True.intro⟩) (verified_append group216_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group211_2States : List Position := (readCodes 9 0xc42f32e32d32c32f61e61a61d61).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_2 : verifiedNodes 0xffffffffcccccccc target 7 group211_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 47 [3140], .cut 15 [133, 3174], .cut 15 [133, 3174], .cut 34 [133, 3174], .cut 50 [133, 3174], .cut 71 [3236], .cut 8 [133, 3174], .cut 9 [133, 3174], .cut 50 [133, 3174]] (by decide +kernel)

def nodeState218 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xfff0fff0ccc0ccc, 0x3333333300000000, 0x5555555544444444], 1152657617735912652, 71777214291247308, 1085102592520621068, 1)

def group218_0States : List Position := (readCodes 4 0x65353351051).map (stepNumber 0xffffffffcccccccc nodeState218)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group218_0 : verifiedNodes 0xffffffffcccccccc target 6 group218_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 101, 3207], .cut 13 [133, 1126], .cut 8 [133, 102], .cut 1 [133, 3174]] (by decide +kernel)

def nodeState219 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xccc0ccc0ccc0ccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x5555555544444444], 922126094231669964, 1152657617735912652, 3689348813882916864, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound219 : excluded 0xffffffffcccccccc target 6 nodeState219 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x1c73cf1c73cf08728f087d17d17823823d17797797d1782b823d179179179079071e8b0f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound218 : excluded 0xffffffffcccccccc target 7 nodeState218 :=
  joinSelected (ps := (group218_0States ++ ([nodeState219] ++ []))) (codes := (readCodes 50 0xd181c7d171c71c73cf1c73cfd17000d170004980870870c7087d1782308728f4f31c74b31c7823d17823d170008661c73cf1c73cfd1782bd174dc7970874dc000a7aa7a000b8f1e81e8b8f)) (by decide) (by decide) (by decide +kernel) (verified_append group218_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState219] from ⟨nodeBound219, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group211_3States : List Position := (readCodes 1 0xe42).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_3 : verifiedNodes 0xffffffffcccccccc target 7 group211_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133, 3174]] (by decide +kernel)

def nodeState220 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c000c00, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444665344, 71777214291247308, 1085102592520621068, 3)

def nodeState221 : Position := ([0xffff0000cccc, 0xff00ff00cc00cc, 0xf000f000c00cccc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 1080880403444714700, 52428, 1080880403444665344, 1)

def group221_0States : List Position := (readCodes 1 0x20).map (stepNumber 0xffffffffcccccccc nodeState221)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group221_0 : verifiedNodes 0xffffffffcccccccc target 5 group221_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3174]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound221 : excluded 0xffffffffcccccccc target 6 nodeState221 :=
  joinSelected (ps := (group221_0States ++ [])) (codes := (readCodes 81 0xd181c7d171c74980870870c7087d178230872eb1c72ab1c7823d17823d178661c7b8f1c77a0b8fd17907907087497087b8fb8f4b30a3b8f1c73c71c71cf797a2bd1779708708f0872877972ab0ab797b87b874dcb8f1c729c1c72dc917917823d1708749708768f2dc4a32ab2dc78f78fb8f0000dc797b97797)) (by decide) (by decide) (by decide +kernel) (verified_append group221_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group220_0States : List Position := (readCodes 3 0x331031230).map (stepNumber 0xffffffffcccccccc nodeState220)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group220_0 : verifiedNodes 0xffffffffcccccccc target 6 group220_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [133, 3174], .cut 3 [133, 101, 3207], .cut 6 [133, 3172, 3207]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound220 : excluded 0xffffffffcccccccc target 7 nodeState220 :=
  joinSelected (ps := ([nodeState221] ++ (group220_0States ++ []))) (codes := (readCodes 51 0xd181c7d171c74980870870c7087d178230874f31c74b31c7823d17823d1786669c1c769c1c7a2bd17a2bd1728f6bb4b36bb4b31c73c71c71cf797a2bd177974dc000a7aa7a000b8f000000b8f)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState221] from ⟨nodeBound221, True.intro⟩) (verified_append group220_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group211_4States : List Position := (readCodes 5 0xc62f52e52d52c52).map (stepNumber 0xffffffffcccccccc nodeState211)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group211_4 : verifiedNodes 0xffffffffcccccccc target 7 group211_4States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [133, 3174], .cut 1 [133, 3174], .cut 40 [133, 3174], .cut 1 [133, 3174], .cut 41 [133, 3174]] (by decide +kernel)

def nodeState222 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444, 0x55ff55ff44cc44cc], 6196766167144350924, 71777214291247308, 6148914690950186052, 1)

def group222_0States : List Position := (readCodes 3 0x73271171).map (stepNumber 0xffffffffcccccccc nodeState222)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group222_0 : verifiedNodes 0xffffffffcccccccc target 6 group222_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 45 [133, 3174], .cut 3 [133, 2085, 3207], .cut 36 [133, 3174]] (by decide +kernel)

def nodeState223 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x50f050f044cc44cc, 0x5555555544444444], 5832250510321403084, 1085102592318504960, 6196766167144350924, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound223 : excluded 0xffffffffcccccccc target 6 nodeState223 :=
  joinSelected (ps := []) (codes := (readCodes 36 0x1c73cf1c74f3d181c7d171c7823d17d178234980870870c7a6e087087866087d178230874dc7977976b3a7a4b34a34a30a3b8fb8f2ec)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group222_1States : List Position := (readCodes 2 0x374074).map (stepNumber 0xffffffffcccccccc nodeState222)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group222_1 : verifiedNodes 0xffffffffcccccccc target 6 group222_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 22 [133, 131], .cut 27 [133, 3174]] (by decide +kernel)

end Rowsffffffffcccccccch11

end SixInput128114
