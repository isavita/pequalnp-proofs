import PEqualNP.Library.SixBySixPatterns
import RestrictionReplay

namespace PEqualNP.SixBySixCircuitSearch.Example4344976887
open PEqualNP.Outside.V_meta_124111__k15_aux (Shard a8 FF mFull)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure PricedShard17 (q : List (ℕ × ℕ)) (m k : ℕ) where
  part : Shard
  ok : chk (T := 4344976887) q m k part.h1 part.h2 part.ph2 part.h3 part.ph3 = false

def pricedPart17 (q : List (ℕ × ℕ)) (m k a b pb c pc : ℕ)
    (ok : chk (T := 4344976887) q m k a b pb c pc = false := by decide +kernel) : PricedShard17 q m k :=
  ⟨⟨a,b,pb,c,pc⟩,ok⟩

lemma priceFromParts17 {m : ℕ} (k : ℕ) (q : List (ℕ × ℕ)) (parts : List (PricedShard17 q m k))
    (prices : Verified q) (small : m < 2 ^ a8 := by decide) (budget : k ≤ 31 := by decide)
    (nested : ∀ p ∈ q, p.1 &&& m = p.1 ∧ k - p.2 ≤ 7 := by decide +kernel)
    (cover : mFull (parts.map PricedShard17.part) = true := by decide +kernel) : Price m (k+1) := by
  apply imp_of_chk (Q := q) small budget nested (verified_mem prices) cover
  intro p hp
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  exact c.ok

def qPrice0 : List (ℕ × ℕ) := [(0xbefbef,12)]
def case0_0 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) (2^89) 0 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff00000000000000000000000000 0
def case0_1 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) (2^89) 0 0 1
def case0_2 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^53) (2^89) 0 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003ffff00000000000000000000000000 0
def case0_3 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^53) (2^89) 0 0 1
def case0_4 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^113) 0 (2^143) 0
def case0_5 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^113) 0 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003ff7c0003fc0000000000000000000000000000 1
def case0_6 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^115) 0 (2^143) 0
def case0_7 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^115) 0 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003ff7c0003f00000000000000000000000000000 1
def case0_8 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^143) 0 0 1
def case0_9 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) (2^143) 0 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003ff000000000000000000000000000000000000 0
def case0_10 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) 0x300000100000000003cc000000000 0 FF 1
def case0_11 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) 0x1fc000300000000c00000003fc30000000000 0 FF 1
def case0_12 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) 0xfcff000003ffc003c0000000000000 0 FF 1
def case0_13 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^37) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fe000000000000003c00000000000000000000 1 FF 1
def case0_14 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^39) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fc00000000000000f0000000ffff0000000000 0 FF 1
def case0_15 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^39) 0x3fc0003fc0300030fffc00300000000000000 1 FF 1
def case0_16 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^39) 0x3fc00000000000000000000000000 0 FF 1
def case0_17 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^41) 0x70003e000000000000000000000 0 FF 1
def case0_18 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^41) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003fffc0003fff800001fffc003fffc0000000000 1 FF 1
def case0_19 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^53) 0x9c0000000000000000000000000000000000 1 FF 1
def case0_20 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^53) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff0000200000003ffff00007fffc003c0000000000000 0 FF 1
def case0_21 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^53) 0x1ff600000000000018000000000000000000000 0 FF 1
def case0_22 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^85) 0x1ff00003fffc0003ffff0003c000000000000000000000 0 FF 1
def case0_23 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^85) 0x300000003c0000003f0000003fc000003ff000003ffc00003e000000000000000000000000000000000000000000000 1 FF 1
def case0_24 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003f8000000e00000000000000000000000000000 1 FF 1
def case0_25 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^89) 0x77c000315ff00000000000000000000000000 0 FF 1
def case0_26 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^113) 0x3ff00000000000000000000000000000000000 0 FF 1
def case0_27 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^113) 0x300000003c0000003f0000003fc000003ff000003ffc00003fff00003c0000000000000000000000000000000000000 1 FF 1
def case0_28 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^113) 0xc0003fc0000000000000000000000000000 0 FF 1
def case0_29 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 (2^143) FF 1 FF 1
def case0_30 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x80000001e00000000000000000000 FF 1 FF 1
def case0_31 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x300000003c0000003f0000003fc000003ff000003800000000000000000000000000000000000000200000000000000 FF 1 FF 1
def case0_32 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x180000000000000000c0000c0c0000000000 FF 1 FF 1
def case0_33 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x1ff000003000000000000 FF 1 FF 1
def case0_34 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x7fc00003fc00000000200000018600000000000100000000000000 FF 1 FF 1
def case0_35 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x440003f4790001c0000000d0f15000000000 FF 1 FF 1
def case0_36 : PricedShard17 qPrice0 0x2fbefbef 13 := pricedPart17 qPrice0 0x2fbefbef 13 0x3f00003ff000000000000000000000000000000000000 FF 1 FF 1
lemma unitPrice0 : Price 0x2fbefbef 14 := priceFromParts17 13 qPrice0 [case0_0,case0_1,case0_2,case0_3,case0_4,case0_5,case0_6,case0_7,case0_8,case0_9,case0_10,case0_11,case0_12,case0_13,case0_14,case0_15,case0_16,case0_17,case0_18,case0_19,case0_20,case0_21,case0_22,case0_23,case0_24,case0_25,case0_26,case0_27,case0_28,case0_29,case0_30,case0_31,case0_32,case0_33,case0_34,case0_35,case0_36] ⟨matrixBound79,trivial⟩


private lemma lastRowFree : Price 0x3fffffff 15 :=
  certified 14 [(0x2fbefbef,14)] ⟨unitPrice0,trivial⟩

/-- The number of distinct completions and a common gate lower bound. -/
def FamilyBound (mask population lower : ℕ) : Prop :=
  Fintype.card (Completion 4344976887 mask) = population ∧
  ∀ (A : Completion 4344976887 mask) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.Monotone2 C →
    PEqualNP.Represents.Represents (fun i j : Fin 6 => A.val (cell i j)) C →
    lower ≤ C.size

private lemma family {mask k f : ℕ} (cert : Price mask (k+1))
    (free : Fintype.card (FreeCell mask) = f) (domain : mask < 2^36) :
    FamilyBound mask (2^f) (k+1) := by
  constructor
  · rw [count_completions, free]
  · exact completion_lower_bound domain cert

/-- The masks select entries of the leased board in row-major order. Each table
in each family needs the indicated number of monotone binary gates. -/
theorem five_completion_families :
    FamilyBound 0xa40a69 134217728 7 ∧
    FamilyBound 0xaebaeb 1048576 11 ∧
    FamilyBound 0xbefbef 65536 12 ∧
    FamilyBound 0x2fbefbef 2048 14 ∧
    FamilyBound 0x3fffffff 64 15 := by
  exact ⟨family (k := 6) (f := 27) matrixBound20 (by decide +kernel) (by decide),
    family (k := 10) (f := 20) matrixBound78 (by decide +kernel) (by decide),
    family (k := 11) (f := 16) matrixBound79 (by decide +kernel) (by decide),
    family (k := 13) (f := 11) unitPrice0 (by decide +kernel) (by decide),
    family (k := 14) (f := 6) lastRowFree (by decide +kernel) (by decide)⟩

#print axioms five_completion_families
end PEqualNP.SixBySixCircuitSearch.Example4344976887
