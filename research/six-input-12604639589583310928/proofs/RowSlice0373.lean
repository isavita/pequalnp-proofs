import RowSlice0372

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound801 : excluded 0xffffffffcccccccc target 6 nodeState801 :=
  joinSelected (ps := []) (codes := (readCodes 58 0x69c0a369c0e31c71c769c9260a39270a392769c92669c9260a39270a39270e649c7977974dc0a37977972a3ba7797797ba77974dc4dc7971d878f78f1d80a378f78f4a31d878f78f1d878f2dc2dc78f7877871d878f1e8)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound799 : excluded 0xffffffffcccccccc target 7 nodeState799 :=
  joinSelected (ps := (group799_0States ++ ([nodeState800] ++ (group799_1States ++ ([nodeState801] ++ []))))) (codes := (readCodes 85 0x82469c82369c1c71c769c92682392782392769c92669c92682392782392786649c7977974dc79782b823797ba7797797ba77974dc4dc7971d878f78f1d878f83382378f1d878f78f1d878f2dc2dc78f7877871d878f69c0a369c0e30000000a30a300000000069c00069c0000000000000877974dc7974dc78f2dc78f2dc1e8)) (by decide) (by decide) (by decide +kernel) (verified_append group799_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState800] from ⟨nodeBound800, True.intro⟩) (verified_append group799_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState801] from ⟨nodeBound801, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))))

def nodeState802 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102592520621068, 3)

def group802_0States : List Position := (readCodes 3 0x353343150).map (stepNumber 0xffffffffcccccccc nodeState802)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group802_0 : verifiedNodes 0xffffffffcccccccc target 6 group802_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [3141, 1126], .cut 1 [69, 38, 1152], .cut 12 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound802 : excluded 0xffffffffcccccccc target 7 nodeState802 :=
  joinSelected (ps := (group802_0States ++ [])) (codes := (readCodes 84 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d8e3a69ce3a69c82392782392700000049c7977974dc79782b823797ba7797797ba708708f087287797c7ac7a7971d878f78f1d878f83382378f1d878f78f1d808709708748778fa7aa7a78f7877871d878f69c92669cfa01e6b8f0001e80a3)) (by decide) (by decide) (by decide +kernel) (verified_append group802_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def group790_1States : List Position := (readCodes 7 0x740e40640d40540c40440).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_1 : verifiedNodes 0xffffffffcccccccc target 7 group790_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 12 [5], .cut 27 [1093], .cut 1 [1093], .cut 27 [1093], .cut 36 [2112], .cut 27 [1093], .cut 1 [3141]] (by decide +kernel)

def nodeState803 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f00000000, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102592318504960, 3435973836, 1085102593598573644, 3)

def group803_0States : List Position := (readCodes 2 0x353343).map (stepNumber 0xffffffffcccccccc nodeState803)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group803_0 : verifiedNodes 0xffffffffcccccccc target 6 group803_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [69, 38, 1152], .cut 12 [5]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound803 : excluded 0xffffffffcccccccc target 7 nodeState803 :=
  joinSelected (ps := (group803_0States ++ [])) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d8e3a69ce3a69c82392782392700000049c7977974dc79782b823797ba7797797ba708708f087287797c7ac7a7971d878f78f1d878f83382378f1d878f78f1d808709708748778fa7aa7a78f7877871d878f69c92669cfa01e60a3)) (by decide) (by decide) (by decide +kernel) (verified_append group803_0 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))

def nodeState804 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group804_0States : List Position := (readCodes 25 0x864b54a54954854b63863b53853b43743742642542442b51851741641541441a60960b50750).map (stepNumber 0xffffffffcccccccc nodeState804)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group804_0 : verifiedNodes 0xffffffffcccccccc target 6 group804_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [5, 1120], .cut 1 [5, 1120, 1127], .cut 36 [3232, 1120, 1127], .cut 35 [1093, 1094], .cut 33 [68, 1094], .cut 34 [1092, 1094], .cut 33 [2116, 1094], .cut 34 [3140, 1094], .cut 29 [1, 1120], .cut 29 [1, 1120], .cut 8 [1061], .cut 55 [1061], .cut 8 [1061], .cut 55 [1061], .cut 26 [5, 1094], .cut 62 [1061], .cut 29 [1, 1120], .cut 29 [1, 1120], .cut 26 [5, 1120, 1127], .cut 27 [1093, 1094], .cut 172 [1061], .cut 24 [1061, 1126], .cut 25 [3141, 1094], .cut 118 [2112, 1094], .cut 26 [5, 1094]] (by decide +kernel)

def group804_1States : List Position := (readCodes 3 0xb64a64964).map (stepNumber 0xffffffffcccccccc nodeState804)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group804_1 : verifiedNodes 0xffffffffcccccccc target 6 group804_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 1 [1061, 1059], .cut 1 [2050, 1094], .cut 36 [1061, 1126]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound804 : excluded 0xffffffffcccccccc target 7 nodeState804 :=
  joinSelected (ps := (group804_0States ++ (group804_1States ++ []))) (codes := (readCodes 186 0x86469c69c823bb082382369c69c864bb086300069c1c70009261c700069c69c00092692600082382300092792700082382300092792700069c69c08792608708769c0870009260c70008238230879270870878230870009279270000004d84dc92649c79769c7977979267974dc69c4dcba7823823797a2b797797823797ba7a2ba23ba7000ba7797000797797000797ba7000ba77970870874dc28f08f4dc08708779728f2871d89261d878f69c78f78f92678f1d869c1d800082382378fc3378f78f82378f000c33c231d80001d878f00078f78f00078f1d80001d878f0870872dc4970972dc08708778f49748778fba77871d87977871d8ba71d878f79778f1e669c69c00092692600069cd181e6926d180000000a3)) (by decide) (by decide) (by decide +kernel) (verified_append group804_0 (verified_append group804_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro)))

def group790_2States : List Position := (readCodes 7 0xc21f60e60d60c60d50950).map (stepNumber 0xffffffffcccccccc nodeState790)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group790_2 : verifiedNodes 0xffffffffcccccccc target 7 group790_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 16 [4, 1088], .cut 16 [4, 1088], .cut 1 [5, 1120], .cut 36 [3232, 1120], .cut 35 [1093], .cut 72 [1088], .cut 3 [5, 1120]] (by decide +kernel)

def nodeState805 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group805_0States : List Position := (readCodes 6 0x243043252152251151).map (stepNumber 0xffffffffcccccccc nodeState805)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group805_0 : verifiedNodes 0xffffffffcccccccc target 6 group805_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [1124, 1125], .cut 33 [2116, 1157], .cut 69 [1091], .cut 8 [1124], .cut 6 [67, 38, 1152], .cut 13 [5, 3168]] (by decide +kernel)

def nodeState806 : Position := ([0xcccccccc, 0xffff0000cccc, 0xf0f0f004c4c4c, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 4238681754586188, 72057589756382412, 1085102593598573644, 0)

def group806_0States : List Position := (readCodes 3 0x162132121).map (stepNumber 0xffffffffcccccccc nodeState806)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group806_0 : verifiedNodes 0xffffffffcccccccc target 5 group806_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [1124], .cut 4 [], .cut 46 []] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound806 : excluded 0xffffffffcccccccc target 6 nodeState806 :=
  joinSelected (ps := (group806_0States ++ [])) (codes := (readCodes 36 0x82469c82369c69c0870870c70879278230871c71c700069c8239278239270874d8087fbb797797000ba778f78f0001d8b8fb8f0a31e8)) (by decide) (by decide) (by decide +kernel) (verified_append group806_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group805_1States : List Position := (readCodes 3 0x353253153).map (stepNumber 0xffffffffcccccccc nodeState805)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group805_1 : verifiedNodes 0xffffffffcccccccc target 6 group805_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 13 [], .cut 13 [5, 3168], .cut 13 [1124]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound805 : excluded 0xffffffffcccccccc target 7 nodeState805 :=
  joinSelected (ps := (group805_0States ++ ([nodeState806] ++ (group805_1States ++ [])))) (codes := (readCodes 77 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d892669c92669c823e3b823e3b00000000000008700008700092669c92669c82382b823a23ba7000000ba708708f0872877971d869c9261d81d88338231d81d80000001d808709708748778fba71d86bb0a30a36bb)) (by decide) (by decide) (by decide +kernel) (verified_append group805_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState806] from ⟨nodeBound806, True.intro⟩) (verified_append group805_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

end Rowsffffffffcccccccch11

end SixInput128114
