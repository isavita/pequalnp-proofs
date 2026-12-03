import RowSlice0218

namespace SixInput128114
open SynthesisBounds TableRestriction

namespace Rowsfff0fff0ccc0ccch8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBound0 : excluded 0xfff0fff0ccc0ccc target 7 nodeState0 :=
  joinSelected (ps := (group0_0States ++ ([nodeState1] ++ (group0_1States ++ (group0_2States ++ ([nodeState3] ++ (group0_3States ++ ([nodeState5] ++ (group0_4States ++ ([nodeState7] ++ (group0_5States ++ []))))))))))) (codes := (readCodes 216 0x8649268240008231c71c70008239268230008641c71c70004dc1c71c700000069c49c0000001c71c70004dc69c4dc0004dc8234dc000c7aa2b82b000c7a8238230004dca2b4dc0004d81c70c700008769c0870000871c70870004d869c4980000879270870008668238230008669278660000878230870000000002870001d81c71c700000069c29c0000001c71c70001d869c1d70001d88231d8000a7ac33833000a7a8238230001d8c331d80002dc0000dc0001d84dc1d80001d80001d80002dc4dc2dc0002dc0870870001d84974870001d80870870002dc4970970000e41c71c70000a39260a30000a31c71c70000e49260e30000000009070002ab4dc4dc0000a3c7a0a30000a34dc4dc0002abc7a2a30000a30870870001e88661e40001e80870870000a38660a30004b31d81d80000a3a7a0a30000a31d81d80004b3a7a4a3)) (by decide) (by decide) (by decide +kernel) (verified_append group0_0 (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 6 [nodeState1] from ⟨nodeBound1, True.intro⟩) (verified_append group0_1 (verified_append group0_2 (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 6 [nodeState3] from ⟨nodeBound3, True.intro⟩) (verified_append group0_3 (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 6 [nodeState5] from ⟨nodeBound5, True.intro⟩) (verified_append group0_4 (verified_append (show verifiedNodes 0xfff0fff0ccc0ccc target 6 [nodeState7] from ⟨nodeBound7, True.intro⟩) (verified_append group0_5 (show verifiedNodes 0xfff0fff0ccc0ccc target 6 [] from True.intro)))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
lemma result : LowU true 0xfff0fff0ccc0ccc target 8 :=
  certifiedStarts (mask := 0xeec0cec08c00040) (flip := true) (pts := points 0x1130313040c0c8c) (states := [[0xccc0ccc, 0xfff00000ccc, 0xf000f000c000c0, 0xff00ff00cc00cc, 0x333033300000000, 0x555055504440444]])
    (by decide +kernel) (by decide +kernel) ⟨nodeBound0, True.intro⟩

end Rowsfff0fff0ccc0ccch8

lemma f_fff0fff0ccc0ccc_8 : LowU true 0xfff0fff0ccc0ccc target 8 := Rowsfff0fff0ccc0ccch8.result

end SixInput128114
