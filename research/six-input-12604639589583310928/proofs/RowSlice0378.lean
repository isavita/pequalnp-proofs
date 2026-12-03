import RowSlice0377

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsffffffffcccccccch11
def nodeState831 : Position := ([0xcccccccc, 0xffff0000cccc, 0xcccccc00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 57646071803316360, 72057589756382412, 3689348815028241476, 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound831 : excluded 0xffffffffcccccccc target 6 nodeState831 :=
  joinSelected (ps := []) (codes := (readCodes 33 0x69c69c926bb04d80870874d84d80870874d8bb0926bb09268234d80874d80874dc797ba779778f1d81d878f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group826_5States : List Position := (readCodes 3 0x963863b53).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_5 : verifiedNodes 0xffffffffcccccccc target 6 group826_5States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 43 [5, 1088], .cut 34 [5, 1088], .cut 45 [2053, 1088]] (by decide +kernel)

def nodeState832 : Position := ([0xcccccccc, 0xffff0000cccc, 0xaaaaaa00888888, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 48038393170921608, 72057589756382412, 6148914690950186052, 2)

def group832_0States : List Position := (readCodes 1 0x132).map (stepNumber 0xffffffffcccccccc nodeState832)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group832_0 : verifiedNodes 0xffffffffcccccccc target 5 group832_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 15 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound832 : excluded 0xffffffffcccccccc target 6 nodeState832 :=
  joinSelected (ps := (group832_0States ++ [])) (codes := (readCodes 33 0x69c69c8238644d80870874d84d80870874d89268648238648234d80874d80874dc79700079778f1d81d878f9070e40e4907)) (by decide) (by decide) (by decide +kernel) (verified_append group832_0 (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group826_6States : List Position := (readCodes 1 0xb63).map (stepNumber 0xffffffffcccccccc nodeState826)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group826_6 : verifiedNodes 0xffffffffcccccccc target 6 group826_6States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 34 [5, 1088]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound826 : excluded 0xffffffffcccccccc target 7 nodeState826 :=
  joinSelected (ps := (group826_0States ++ ([nodeState827] ++ (group826_1States ++ ([nodeState828] ++ (group826_2States ++ ([nodeState829] ++ (group826_3States ++ ([nodeState830] ++ (group826_4States ++ ([nodeState831] ++ (group826_5States ++ ([nodeState832] ++ (group826_6States ++ [])))))))))))))) (codes := (readCodes 168 0x8649261c7823bb01c7823926823864bb08634d8e3a4d8087926087087e3a0874d89264d84d88234d80879270870878230874d89274d8000926926000e3ae3a000926926000e3ae3a000823823000e3be3b000823823000e3be3b000087087000fbbfbb000087087000fbbfbb000926926ba7b2eba7ba7926926000b2eb26ba7823823000a2b82b000823823ba7a2ba23ba708708700028f08f000087087ba728f2870000007971d89261d8000d369360009269261d8d361d81d88231d8000c338330008238231d8c331d81d80870870004970970000870871d849748700000078f000ba7ba71d80001d8000000000907000907907000907000000000)) (by decide) (by decide) (by decide +kernel) (verified_append group826_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState827] from ⟨nodeBound827, True.intro⟩) (verified_append group826_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState828] from ⟨nodeBound828, True.intro⟩) (verified_append group826_2 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState829] from ⟨nodeBound829, True.intro⟩) (verified_append group826_3 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState830] from ⟨nodeBound830, True.intro⟩) (verified_append group826_4 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState831] from ⟨nodeBound831, True.intro⟩) (verified_append group826_5 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState832] from ⟨nodeBound832, True.intro⟩) (verified_append group826_6 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))))))))))

def group819_2States : List Position := (readCodes 6 0xf31e31d31c31f21e21).map (stepNumber 0xffffffffcccccccc nodeState819)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group819_2 : verifiedNodes 0xffffffffcccccccc target 7 group819_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 3 [5, 1088], .cut 3 [5, 1088], .cut 6 [5, 1088], .cut 13 [5, 1088], .cut 6 [5, 1088], .cut 6 [5, 1088]] (by decide +kernel)

def nodeState833 : Position := ([0xcccccccc, 0x333300004444, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x5555555544444444], 56294136366148, 281470681795788, 3689348815028241476, 0)

def group833_0States : List Position := (readCodes 15 0x841b31731331a31931531131831b21721710610510410).map (stepNumber 0xffffffffcccccccc nodeState833)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group833_0 : verifiedNodes 0xffffffffcccccccc target 6 group833_0States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 19 [5, 1088, 6], .cut 48 [1061, 38, 1120], .cut 33 [5, 1088], .cut 1 [36, 38, 1120], .cut 60 [5, 1088], .cut 62 [2084], .cut 3 [5, 1088], .cut 4 [5, 1088], .cut 199 [5, 1088], .cut 4 [5, 1088], .cut 3 [5, 1088, 6], .cut 3 [5, 1088], .cut 3 [5, 1088, 6], .cut 3 [5, 1088], .cut 6 [5, 1088]] (by decide +kernel)

def nodeState834 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0xf0f3f3f0c0c4c4c, 0x3333333344444444, 0x5555555544444444], 1085155575237200972, 56294136366148, 1085102592520621068, 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound834 : excluded 0xffffffffcccccccc target 6 nodeState834 :=
  joinSelected (ps := []) (codes := (readCodes 61 0x69c69c823863926bb0926bb0823927823d378260870878668230870879234974dc7977974dc4dc7977974dc7974dc4dc79708708f0872871d8d369261d81d88338231d878f78f2dc1d80872dc0874870dc7971d8797d17907907d17)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro)

def group833_1States : List Position := (readCodes 9 0x552b61a61961861b51751b41a41).map (stepNumber 0xffffffffcccccccc nodeState833)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group833_1 : verifiedNodes 0xffffffffcccccccc target 6 group833_1States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 6 [5, 1088, 6], .cut 6 [5, 1088], .cut 200 [5, 1088], .cut 200 [5, 1088], .cut 19 [5, 1088, 6], .cut 48 [5, 1088, 1091], .cut 48 [2049, 38, 1120], .cut 33 [5, 1088], .cut 47 [4, 1088]] (by decide +kernel)

def nodeState835 : Position := ([0xcccccccc, 0x333300004444, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3333ffff4444cccc, 0x5555555544444444], 3689573991573671116, 281470681795788, 3689348815028241476, 1)

def nodeState836 : Position := ([0xcccccccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3333cccc44448888, 0x5555555544444444], 3689517697437304968, 56294136366148, 3689573991573671116, 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound836 : excluded 0xffffffffcccccccc target 5 nodeState836 :=
  joinSelected (ps := []) (codes := (readCodes 44 0x1d878f78f1d81d71d7c23c6378f1d878f1d84d80870874d80874870970874d80870874d84dc7977974dc1d878f7877874dc7977974dc08708f087287907917d07907)) (by decide) (by decide) (by decide +kernel) (show verifiedNodes 0xffffffffcccccccc target 4 [] from True.intro)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound835 : excluded 0xffffffffcccccccc target 6 nodeState835 :=
  joinSelected (ps := ([nodeState836] ++ [])) (codes := (readCodes 42 0x1d8bc09261d81d71d7c23c63c334d80870874d80d80870871d84d80870874d84dc7977974dc1d87977973d84dc7977974dc08708f0872870001d89079074e4)) (by decide) (by decide) (by decide +kernel) (verified_append (show verifiedNodes 0xffffffffcccccccc target 5 [nodeState836] from ⟨nodeBound836, True.intro⟩) (show verifiedNodes 0xffffffffcccccccc target 5 [] from True.intro))

def group833_2States : List Position := (readCodes 4 0xa62962752a52).map (stepNumber 0xffffffffcccccccc nodeState833)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma group833_2 : verifiedNodes 0xffffffffcccccccc target 6 group833_2States :=
  verified_by_tree (by decide) validPoints floorAvailable _ [.cut 60 [5, 1088], .cut 200 [5, 1088], .cut 73 [36], .cut 15 [5, 1088, 6]] (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound833 : excluded 0xffffffffcccccccc target 7 nodeState833 :=
  joinSelected (ps := (group833_0States ++ ([nodeState834] ++ (group833_1States ++ ([nodeState835] ++ (group833_2States ++ [])))))) (codes := (readCodes 147 0xc7492669cc33bb069cc33926926c74bb0bb04d8e3a4d8087926087087e3a0874d89264d84d8c334d8087d37087087c330874d8d374d84dc9264dc797b2e7977979267974dcb2e4dc4dcc334dc797e3b797797c337974dce3b4dc7970870874dc28f08f4dc08708779728f2871d89261d8000d36d360009269261d8d361d81d80001d8000c33c33000000c23000926926000bb0bb0000926926000bb0bb000000082300008708700049749700008708700049749700000000000079779700000000000079779700000078fd17000d17907000907907000907d17000d17)) (by decide) (by decide) (by decide +kernel) (verified_append group833_0 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState834] from ⟨nodeBound834, True.intro⟩) (verified_append group833_1 (verified_append (show verifiedNodes 0xffffffffcccccccc target 6 [nodeState835] from ⟨nodeBound835, True.intro⟩) (verified_append group833_2 (show verifiedNodes 0xffffffffcccccccc target 6 [] from True.intro))))))

def nodeState837 : Position := ([0xcccccccc, 0xffff0000cccc, 0xff00ff00cc00cc, 0xf0f0f0f0c0c0c0c, 0x3333333344444444, 0x3333ffff4444cccc, 0x5555555544444444], 3689573991573671116, 281470681795788, 3689348815028241476, 1)

end Rowsffffffffcccccccch11

end SixInput128114
