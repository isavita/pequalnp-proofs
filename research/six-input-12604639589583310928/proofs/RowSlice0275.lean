import RowSlice0274

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def group252_1States : List Position := (readCodes 2 0x851b41).map (stepNumber 0xffffffffcccccccc nodeState252)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group252_1 : verifiedNodes 0xffffffffcccccccc target 7 group252_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 8 [133], .cut 26 [133]] (by decide +kernel)

def nodeState253 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x3333333300000000, 0x5555555544444444], 1085102593598573644, 1145324612, 1085102592520621068, 1)

def group253_0States : List Position := (readCodes 6 0x351051350250150050).map (stepNumber 0xffffffffcccccccc nodeState253)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group253_0 : verifiedNodes 0xffffffffcccccccc target 6 group253_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 27 [133], .cut 27 [1093], .cut 27 [], .cut 0 [3141], .cut 12 [133, 38], .cut 1 [133, 3174]] (by decide +kernel)

def nodeState254 : Position := ([0xcccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f0f0f4c4c4c4c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

def group254_0States : List Position := (readCodes 1 0x341).map (stepNumber 0xffffffffcccccccc nodeState254)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group254_0 : verifiedNodes 0xffffffffcccccccc target 5 group254_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 3173, 1127]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound254 : excluded 0xffffffffcccccccc target 6 nodeState254 :=
  joinSelected (ps := (group254_0States ++ [])) (codes := (readCodes 58 0xd18823d18fa01c71c7d17d18823d17d1792769c0870870c78230870879274d8d18797797f18823797797a23d17797797ba708708f087287918918926d18823a5ca5c4a3000d1791791708749708749785c797ba77970a3)) (by decide) (by decide) (by decide +kernel) (verified_append group254_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group253_1States : List Position := (readCodes 2 0x352052).map (stepNumber 0xffffffffcccccccc nodeState253)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group253_1 : verifiedNodes 0xffffffffcccccccc target 6 group253_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 33 [133, 101], .cut 34 [133, 3173]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound253 : excluded 0xffffffffcccccccc target 7 nodeState253 :=
  joinSelected (ps := (group253_0States ++ ([nodeState254] ++ (group253_1States ++ [])))) (codes := (readCodes 81 0x82469c82369c1c71c769c92682392782392769c0870870c70879278230874d849c7977974dc79782b823797ba7797797ba708708f08728792669c92669c823833823c23000a7aa7a000087497087497ba7797ba779769c92669cfa00000004b34b30000874b30877bb797ba7797ba74b3a7a4a3000000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group253_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState254] from ⟨nodeBound254, True.intro⟩) (verified_append group253_1 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))

def group252_2States : List Position := (readCodes 2 0xb51a51).map (stepNumber 0xffffffffcccccccc nodeState252)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group252_2 : verifiedNodes 0xffffffffcccccccc target 7 group252_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [133], .cut 26 [133]] (by decide +kernel)

def nodeState255 : Position := ([0xcccc, 0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 3689348815028241476, 1145324612, 3689348813882916864, 1)

def group255_0States : List Position := (readCodes 18 0x761561751551b31831721a21921521b50750350a50950550150850).map (stepNumber 0xffffffffcccccccc nodeState255)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group255_0 : verifiedNodes 0xffffffffcccccccc target 6 group255_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5, 1088], .cut 15 [5, 1088], .cut 0 [1061], .cut 15 [5, 1088], .cut 15 [5, 1088], .cut 34 [], .cut 34 [133], .cut 34 [5, 1088], .cut 7 [3236, 38, 1120], .cut 7 [3236, 38, 1120], .cut 0 [5, 1088], .cut 2 [5, 1088], .cut 8 [133, 38, 1120], .cut 11 [133, 38, 1120], .cut 1 [133, 1094], .cut 1 [133], .cut 36 [133, 3265, 1120], .cut 72 [133, 1089]] (by decide +kernel)

def nodeState256 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group256_0States : List Position := (readCodes 1 0x331).map (stepNumber 0xffffffffcccccccc nodeState256)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group256_0 : verifiedNodes 0xffffffffcccccccc target 5 group256_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 7 [3236, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound256 : excluded 0xffffffffcccccccc target 6 nodeState256 :=
  joinSelected (ps := (group256_0States ++ [])) (codes := (readCodes 42 0x1c71c78238634d80870874d84d80870874d8926a3a926f2e823a7a823e2b087fab087bbb926ba7926b2682382b823a2308708f087287797000917917a7a78f)) (by decide) (by decide) (by decide +kernel) (verified_append group256_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group255_1States : List Position := (readCodes 4 0x852b42842a32).map (stepNumber 0xffffffffcccccccc nodeState255)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group255_1 : verifiedNodes 0xffffffffcccccccc target 6 group255_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [133, 38, 1120], .cut 6 [133, 38, 1120], .cut 6 [133, 38, 1120], .cut 60 [5, 1088]] (by decide +kernel)

def nodeState257 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333000044440000, 0x3333333344444444, 0x5555555544444444], 3689292520891875328, 281470681795788, 3689348815028241476, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound257 : excluded 0xffffffffcccccccc target 6 nodeState257 :=
  joinSelected (ps := []) (codes := (readCodes 42 0x1c71c7823863d26926936926c234d80870874d84d80870874d80874974970874dc7977974dc4dc7977974dc4dc7977974dc08708f087287917917d174e478f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group255_2States : List Position := (readCodes 2 0xa62962).map (stepNumber 0xffffffffcccccccc nodeState255)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group255_2 : verifiedNodes 0xffffffffcccccccc target 6 group255_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 73 [133], .cut 15 [133, 38, 1120]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound255 : excluded 0xffffffffcccccccc target 7 nodeState255 :=
  joinSelected (ps := (group255_0States ++ ([nodeState256] ++ (group255_1States ++ ([nodeState257] ++ (group255_2States ++ [])))))) (codes := (readCodes 189 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d84dc9264dc797b2e7977979267974dcb2e4dc4dc8234dc797a2b7977978237974dca2b4dc7970870874dc28f08f4dc08708779728f287a7a926926000d36936000926926a7ad36d26000823823a7ac33833a7a823823000c33c23000087087a7a497497a7a087087000497497a7aba7ba7000797797000ba7ba7a7a7977974f40004f4d17926d17d17000d174f4926fa04f40004b3d17823d17d17000d174f4823823d170870874f48668664f4087087d17866c17000797797d17ba7d17d17797797000ba7ba7d17000d17000a7aa7a000000917000000000000823823000000000000823823)) (by decide) (by decide) (by decide +kernel) (verified_append group255_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState256] from ⟨nodeBound256, True.intro⟩) (verified_append group255_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState257] from ⟨nodeBound257, True.intro⟩) (verified_append group255_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def group252_3States : List Position := (readCodes 8 0x772a72972572b71771961561).map (stepNumber 0xffffffffcccccccc nodeState252)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group252_3 : verifiedNodes 0xffffffffcccccccc target 7 group252_3States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 62 [133], .cut 16 [100, 37], .cut 72 [133], .cut 1 [133, 3110], .cut 36 [133, 3265], .cut 36 [133, 3265], .cut 35 [133], .cut 72 [133]] (by decide +kernel)

def nodeState258 : Position := ([0xcccc, 0x44444444, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00cccccc, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589756382412, 281470681795788, 71777214291247308, 1)

def group258_0States : List Position := (readCodes 1 0x141).map (stepNumber 0xffffffffcccccccc nodeState258)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group258_0 : verifiedNodes 0xffffffffcccccccc target 6 group258_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [133, 1157]] (by decide +kernel)

def nodeState259 : Position := ([0xcccc, 0xcccccccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x3333333300000000, 0x5555555544444444], 72057589751908488, 1145324612, 72057589756382412, 3)

def nodeState260 : Position := ([0xcccc, 0xff00ff00cc00cc, 0xffffff00888888, 0xf0f0f0f0c0c0c0c, 0x33333333cccccccc, 0x5555555544444444], 3689348817318890700, 3435973836, 3689348813882916864, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound260 : excluded 0xffffffffcccccccc target 5 nodeState260 :=
  joinSelected (ps := []) (codes := (readCodes 41 0x918823918fa04d80870874d88230870879239189171c71c78239179174a38170874d8087918797797b18f97797797a2308708f0872877974dc917797f8f)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

end Rowsffffffffcccccccch11

end SixInput128114
