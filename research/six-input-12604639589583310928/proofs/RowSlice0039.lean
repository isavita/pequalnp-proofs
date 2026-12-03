import RowSlice0038

namespace SixInput128114
open SynthesisBounds TableRestriction

def trace_300030c0c0c0c0_6_0 : List Nat := [0x1081081081083, 0x60060001064063, 0x63001060060001, 0x420208a0001063, 0x880063001800042, 0x800800880800800, 0x800010810808a0, 0x41060001042041, 0x800880060001880, 0x800800880060001, 0x810808a2880880, 0x20001800063001, 0x42020820023020, 0x880064001800042, 0x880]
def trace_300030c0c0c0c0_6 : List Nat := trace_300030c0c0c0c0_6_0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_300030c0c0c0c0_6 : LowU true 0x300030c0c0c0c0 target 6 :=
  prove_lowU_T true true 0x300030c0c0c0c0 target 0x20002080c04040 [7, 15, 30, 36, 52] [0x80, 0x8000, 0x40000000, 0x1000000000, 0x10000000000000] [0xc000c000, 0x30003000c000c0, 0x300030c000c000] [3, 4, 4] 5 trace_300030c0c0c0c0_6
    (by decide +kernel) (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c000c000_3⟩, ⟨⟨by decide, by decide, by decide, f_30003000c000c0_4⟩, ⟨⟨by decide, by decide, by decide, f_300030c000c000_4⟩, True.intro⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_30303030c0c0c0c0_6 : LowU true 0x30303030c0c0c0c0 target 6 :=
  prove_lowU true true 0x30303030c0c0c0c0 target 0x2020202080c04040 [7, 15, 30, 36, 44, 52, 60] [0x300030c0c0c0c0] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_300030c0c0c0c0_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_4444404088888080_6 : LowU true 0x4444404088888080 target 6 :=
  prove_lowU true true 0x4444404088888080 target 0x444004088800000 [7, 15, 19, 46, 62] [0x4444000088880000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444000088880000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ccccc0c088888080_6 : LowU true 0xccccc0c088888080 target 6 :=
  prove_lowU true true 0xccccc0c088888080 target 0x8ccc80c088800000 [7, 15, 19, 46, 62] [0x4444404088888080] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_4444404088888080_6⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ff00c0000000c000_5 : LowU true 0xff00c0000000c000 target 5 :=
  prove_lowU true true 0xff00c0000000c000 target 0xae00800000004000 [15, 46, 56, 60, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cf00c0000000c000_5 : LowU true 0xcf00c0000000c000 target 5 :=
  prove_lowU true true 0xcf00c0000000c000 target 0x8e00800000004000 [15, 46, 56, 62] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_cfcfc0c00000c0c0_6 : LowU true 0xcfcfc0c00000c0c0 target 6 :=
  prove_lowU true true 0xcfcfc0c00000c0c0 target 0x8ecc80c000004040 [7, 15, 46, 48, 49, 56, 62] [0xcf00c0000000c000] [5] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_cf00c0000000c000_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0c0c00000c0c0_5 : LowU true 0xf0c0c00000c0c0 target 5 :=
  prove_lowU true true 0xf0c0c00000c0c0 target 0xe080c000004040 [7, 15, 46, 52] [0xc0000000c000] [3] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0000000c000_3⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_f0f0c0c00000c0c0_5 : LowU true 0xf0f0c0c00000c0c0 target 5 :=
  prove_lowU true true 0xf0f0c0c00000c0c0 target 0xa0e080c000004040 [7, 15, 46, 52, 60, 62] [0xf0c0c00000c0c0] [5] 4
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_f0c0c00000c0c0_5⟩, True.intro⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_ffffc0c00000c0c0_7 : LowU true 0xffffc0c00000c0c0 target 7 :=
  prove_lowU true true 0xffffc0c00000c0c0 target 0xaeec80c000004040 [7, 15, 46, 48, 49, 52, 56, 60, 62] [0xc0c00000c0c0, 0xffff000000000000, 0xff00c0000000c000, 0xcfcfc0c00000c0c0, 0xf0f0c0c00000c0c0] [4, 5, 5, 6, 5] 6
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_c0c00000c0c0_4⟩, ⟨⟨by decide, by decide, by decide, f_ffff000000000000_5⟩, ⟨⟨by decide, by decide, by decide, f_ff00c0000000c000_5⟩, ⟨⟨by decide, by decide, by decide, f_cfcfc0c00000c0c0_6⟩, ⟨⟨by decide, by decide, by decide, f_f0f0c0c00000c0c0_5⟩, True.intro⟩⟩⟩⟩⟩ (by decide +kernel)


set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
lemma f_fafa0000c8c80000_6 : LowU true 0xfafa0000c8c80000 target 6 :=
  prove_lowU true true 0xfafa0000c8c80000 target 0xaae8000088c00000 [19, 30, 49, 52, 60, 62] [0xfa0000c8c80000] [6] 5
    (by decide +kernel) ⟨⟨by decide, by decide, by decide, f_fa0000c8c80000_6⟩, True.intro⟩ (by decide +kernel)

end SixInput128114
