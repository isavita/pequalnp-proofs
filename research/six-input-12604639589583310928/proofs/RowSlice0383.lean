import RowSlice0382

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState866 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3ff03ff04cc04cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 287953295007024332, 71777214291247308, 217020518531073028, 1)

def group866_0States : List Position := (readCodes 1 0x53).map (stepNumber 0xffffffffcccccccc nodeState866)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group866_0 : verifiedNodes 0xffffffffcccccccc target 5 group866_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088, 4]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound866 : excluded 0xffffffffcccccccc target 6 nodeState866 :=
  joinSelected (ps := (group866_0States ++ [])) (codes := (readCodes 45 0x1c71c78238634d80870874d84d80870874d8926b2e926b2e823a2b82300008728f087bab926b2e926b2e823c7a823a23087bab08728779778f1d81d878fb0f907907b0f)) (by decide) (by decide) (by decide +kernel) (verified_append group866_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group865_1States : List Position := (readCodes 11 0x554b63a63963863b53753b43743732632).map (stepNumber 0xffffffffcccccccc nodeState865)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group865_1 : verifiedNodes 0xffffffffcccccccc target 6 group865_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [5, 1088], .cut 38 [5, 1088], .cut 204 [5, 1088], .cut 62 [2082], .cut 205 [5], .cut 17 [1056], .cut 66 [5, 1088, 4], .cut 24 [5, 1088, 1091], .cut 64 [34, 38, 1120], .cut 26 [5, 1088], .cut 17 [3136]] (by decide +kernel)

def nodeState867 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x303030304040404, 0x3333333344444444, 0x3f3f3f3f4c4c4c4c, 0x5555555544444444], 4557430889017789516, 1085102592520621068, 3689348815028241476, 1)

def nodeState868 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3333333344444444, 0x3c3c3c3c48484848, 0x5555555544444444], 4340410370486716488, 217020518531073028, 4557430889017789516, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound868 : excluded 0xffffffffcccccccc target 5 nodeState868 :=
  joinSelected (ps := []) (codes := (readCodes 24 0x4d80870874d80c70c79238670874d80874d808728708708f0874870870970878070871e4)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound867 : excluded 0xffffffffcccccccc target 6 nodeState867 :=
  joinSelected (ps := ([nodeState868] ++ [])) (codes := (readCodes 22 0x4d8bab9264d80c70c7923bb09270004d8797797ba70d878f78f1d84d89079071e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState868] from ⟨nodeBound868, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group865_2States : List Position := (readCodes 4 0xb65865754a54).map (stepNumber 0xffffffffcccccccc nodeState865)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group865_2 : verifiedNodes 0xffffffffcccccccc target 6 group865_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 204 [5, 1088], .cut 205 [5], .cut 64 [5, 1088, 4], .cut 72 [1056, 3]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound865 : excluded 0xffffffffcccccccc target 7 nodeState865 :=
  joinSelected (ps := (group865_0States ++ ([nodeState866] ++ (group865_1States ++ ([nodeState867] ++ (group865_2States ++ [])))))) (codes := (readCodes 87 0x9261c7927bb01c7927926926000bb0bae4d8e3a4d8bab926926babe3abab4d89264d84d80004d8000927927000000923000e3ae3a000926926000e3ae3a000926926000000823000000087797000797c7a000c7ac7a000c7a79700079778f00078fa7a000a7aa7a000a7a78f00078f907000907000000000000000000907000907)) (by decide) (by decide) (by decide +kernel) (verified_append group865_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState866] from ⟨nodeBound866, True.intro⟩) (verified_append group865_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState867] from ⟨nodeBound867, True.intro⟩) (verified_append group865_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState869 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3f3f3f3f4c4c4c4c, 0x5555555544444444], 4557430889017789516, 1085102592520621068, 3689348815028241476, 1)

def group869_0States : List Position := (readCodes 4 0x750650550450).map (stepNumber 0xffffffffcccccccc nodeState869)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group869_0 : verifiedNodes 0xffffffffcccccccc target 6 group869_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5, 1088], .cut 24 [5, 1088, 1159], .cut 27 [2053, 1088], .cut 24 [5, 1088, 3207]] (by decide +kernel)

def nodeState870 : Position := ([0xcccccccc, 0x3f3f00004c4c, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 69539815509068, 281470681795788, 4557430889017789516, 0)

def group870_0States : List Position := (readCodes 2 0x331131).map (stepNumber 0xffffffffcccccccc nodeState870)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group870_0 : verifiedNodes 0xffffffffcccccccc target 5 group870_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 4 [5, 1088], .cut 3 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound870 : excluded 0xffffffffcccccccc target 6 nodeState870 :=
  joinSelected (ps := (group870_0States ++ [])) (codes := (readCodes 49 0x69c69c8238634d80870874d84d80870874d84dc7977974dc4dc7977974dc08708f0872871d8d369261d8926bb0926bb0823927823c3308749708749700079700079778fd17907907d17)) (by decide) (by decide) (by decide +kernel) (verified_append group870_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group869_1States : List Position := (readCodes 6 0x652552452751651551).map (stepNumber 0xffffffffcccccccc nodeState869)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group869_1 : verifiedNodes 0xffffffffcccccccc target 6 group869_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [5, 1088], .cut 60 [5, 1088], .cut 13 [5, 1088], .cut 8 [5, 1088], .cut 55 [5, 1088], .cut 8 [5, 1088]] (by decide +kernel)

def nodeState871 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3f003f004c004c00, 0x5555555544444444], 4539697694897097728, 71777214291247308, 4557430889017789516, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound871 : excluded 0xffffffffcccccccc target 6 nodeState871 :=
  joinSelected (ps := []) (codes := (readCodes 37 0xb2e926b2e9261c71c7823863823a2ba2b8234d80870874d808728f28f0874d80870874d8926ba7926ba87971d878f78f1d8907b0fb0f907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group869_2States : List Position := (readCodes 1 0x643).map (stepNumber 0xffffffffcccccccc nodeState869)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group869_2 : verifiedNodes 0xffffffffcccccccc target 6 group869_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 116 [5, 1088]] (by decide +kernel)

def nodeState872 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3030303040404040, 0x3333333344444444, 0x3f3f3f3f4c4c4c4c, 0x5555555544444444], 3472328296497168448, 1085102592520621068, 3689348815028241476, 3)

def group872_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState872)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group872_0 : verifiedNodes 0xffffffffcccccccc target 5 group872_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound872 : excluded 0xffffffffcccccccc target 6 nodeState872 :=
  joinSelected (ps := (group872_0States ++ [])) (codes := (readCodes 27 0x4d8bab9264d869c69c82386382786608708782600092308728708708f0874870870970878070870e4)) (by decide) (by decide) (by decide +kernel) (verified_append group872_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group869_3States : List Position := (readCodes 1 0x753).map (stepNumber 0xffffffffcccccccc nodeState869)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group869_3 : verifiedNodes 0xffffffffcccccccc target 6 group869_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 17 [1056]] (by decide +kernel)

def nodeState873 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0x3030303040404040, 0x3333333344444444, 0x3f3f3f3f4c4c4c4c, 0x5555555544444444], 3472328296497168448, 1085102592520621068, 4557430889017789516, 3)

def group873_0States : List Position := (readCodes 1 0x353).map (stepNumber 0xffffffffcccccccc nodeState873)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group873_0 : verifiedNodes 0xffffffffcccccccc target 5 group873_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound873 : excluded 0xffffffffcccccccc target 6 nodeState873 :=
  joinSelected (ps := (group873_0States ++ [])) (codes := (readCodes 27 0x4d8bab9264d869c69c82386382786608708782600092308728708708f0874870870970878070870e4)) (by decide) (by decide) (by decide +kernel) (verified_append group873_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group869_4States : List Position := (readCodes 6 0xb65a65965865b54754).map (stepNumber 0xffffffffcccccccc nodeState869)

end Rowsffffffffcccccccch11

end SixInput128114
