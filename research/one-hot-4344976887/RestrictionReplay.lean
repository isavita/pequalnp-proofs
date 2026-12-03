import PEqualNP.Library.SixBySixCircuitSearch

namespace PEqualNP.SixBySixCircuitSearch.Example4344976887
open PEqualNP.Outside.V_meta_124111__k15_aux (FF FULL)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each price excludes cheaper circuits on the entries specified by its mask. -/
abbrev Price := Imp (T := 4344976887)

def Verified : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: ps => Price p.1 p.2 ∧ Verified ps
lemma verified_mem {ps : List (ℕ × ℕ)} (ok : Verified ps) : ∀ p ∈ ps, Price p.1 p.2 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact ok.1
    · exact ih ok.2 _ h

lemma certified {m : ℕ} (k : ℕ) (prices : List (ℕ × ℕ)) (evidence : Verified prices)
    (domain : m < 2^36 := by decide) (budget : k ≤ 31 := by decide)
    (nested : ∀ p ∈ prices, p.1 &&& m = p.1 ∧ k - p.2 ≤ 7 := by decide +kernel)
    (searched : chk (T := 4344976887) prices m k FF FF 1 FF 1 = false := by decide +kernel) :
    Price m (k+1) :=
  exclusion_of_replay 4344976887 m k prices domain budget nested (verified_mem evidence) searched

lemma matrixBound0 : Price 0x3cf00000f 7 :=
  certified 6 [] trivial

lemma matrixBound1 : Price 0x3cf3c0000 7 :=
  certified 6 [] trivial

lemma matrixBound2 : Price 0x2cb2c000b 7 :=
  certified 6 [] trivial

lemma matrixBound3 : Price 0x34d34000d 7 :=
  certified 6 [] trivial

lemma matrixBound4 : Price 0x3cf3c000f 10 :=
  certified 9 [(0x3cf00000f, 7), (0x3cf3c0000, 7), (0x2cb2c000b, 7), (0x34d34000d, 7)] ⟨matrixBound0, matrixBound1, matrixBound2, matrixBound3, trivial⟩

lemma matrixBound5 : Price 0xbefbc002f 11 :=
  certified 10 [(0x3cf3c000f, 10)] ⟨matrixBound4, trivial⟩

lemma matrixBound6 : Price 0x3cf0003c0 7 :=
  certified 6 [] trivial

lemma matrixBound7 : Price 0x2cb2c02c0 7 :=
  certified 6 [] trivial

lemma matrixBound8 : Price 0x34d340340 7 :=
  certified 6 [] trivial

lemma matrixBound9 : Price 0x3cf3c03c0 10 :=
  certified 9 [(0x3cf0003c0, 7), (0x3cf3c0000, 7), (0x2cb2c02c0, 7), (0x34d340340, 7)] ⟨matrixBound6, matrixBound1, matrixBound7, matrixBound8, trivial⟩

lemma matrixBound10 : Price 0xbefbc0bc0 11 :=
  certified 10 [(0x3cf3c03c0, 10)] ⟨matrixBound9, trivial⟩

lemma matrixBound11 : Price 0x3cf3c03cf 11 :=
  certified 10 [(0x3cf3c000f, 10)] ⟨matrixBound4, trivial⟩

lemma matrixBound12 : Price 0x9e70009c0 7 :=
  certified 6 [] trivial

lemma matrixBound13 : Price 0x9e79c0000 7 :=
  certified 6 [] trivial

lemma matrixBound14 : Price 0x8e38c08c0 7 :=
  certified 6 [] trivial

lemma matrixBound15 : Price 0x965940940 7 :=
  certified 6 [] trivial

lemma matrixBound16 : Price 0x9e79c09c0 10 :=
  certified 9 [(0x9e70009c0, 7), (0x9e79c0000, 7), (0x8e38c08c0, 7), (0x965940940, 7)] ⟨matrixBound12, matrixBound13, matrixBound14, matrixBound15, trivial⟩

lemma matrixBound17 : Price 0x9e79c09e7 11 :=
  certified 10 [(0x9e79c09c0, 10)] ⟨matrixBound16, trivial⟩

lemma matrixBound18 : Price 0xac0ac0aeb 9 :=
  certified 8 [] trivial

lemma matrixBound19 : Price 0xac0aeb 8 :=
  certified 7 [] trivial

lemma matrixBound20 : Price 0xa40a69 7 :=
  certified 6 [] trivial

lemma matrixBound21 : Price 0xaebac002b 8 :=
  certified 7 [] trivial

lemma matrixBound22 : Price 0xaebac0ac0 8 :=
  certified 7 [] trivial

lemma matrixBound23 : Price 0x2cb2c02cb 8 :=
  certified 7 [] trivial

lemma matrixBound24 : Price 0x8e38c08e3 8 :=
  certified 7 [] trivial

lemma matrixBound25 : Price 0xaeb000aeb 7 :=
  certified 6 [] trivial

lemma matrixBound26 : Price 0xaebac0aeb 11 :=
  certified 10 [(0xac0ac0aeb, 9), (0xac0aeb, 8), (0xa40a69, 7), (0xaebac002b, 8), (0xaebac0ac0, 8), (0x2cb2c02cb, 8), (0x8e38c08e3, 8), (0x2cb2c000b, 7), (0x2cb2c02c0, 7), (0x8e38c08c0, 7), (0xaeb000aeb, 7)] ⟨matrixBound18, matrixBound19, matrixBound20, matrixBound21, matrixBound22, matrixBound23, matrixBound24, matrixBound2, matrixBound7, matrixBound14, matrixBound25, trivial⟩

lemma matrixBound27 : Price 0x2db40b6d 9 :=
  certified 8 [] trivial

lemma matrixBound28 : Price 0xb40b6d 8 :=
  certified 7 [] trivial

lemma matrixBound29 : Price 0xb6db4002d 8 :=
  certified 7 [] trivial

lemma matrixBound30 : Price 0xb6db40b40 8 :=
  certified 7 [] trivial

lemma matrixBound31 : Price 0x34d34034d 8 :=
  certified 7 [] trivial

lemma matrixBound32 : Price 0x965940965 8 :=
  certified 7 [] trivial

lemma matrixBound33 : Price 0xb6d000b6d 7 :=
  certified 6 [] trivial

lemma matrixBound34 : Price 0xb6db40b6d 11 :=
  certified 10 [(0x2db40b6d, 9), (0xb40b6d, 8), (0xa40a69, 7), (0xb6db4002d, 8), (0xb6db40b40, 8), (0x34d34034d, 8), (0x965940965, 8), (0x34d34000d, 7), (0x34d340340, 7), (0x965940940, 7), (0xb6d000b6d, 7)] ⟨matrixBound27, matrixBound28, matrixBound20, matrixBound29, matrixBound30, matrixBound31, matrixBound32, matrixBound3, matrixBound8, matrixBound15, matrixBound33, trivial⟩

lemma matrixBound35 : Price 0x2fbc0bef 10 :=
  certified 9 [(0x2db40b6d, 9)] ⟨matrixBound27, trivial⟩

lemma matrixBound36 : Price 0xbc0bc0bef 10 :=
  certified 9 [(0xac0ac0aeb, 9)] ⟨matrixBound18, trivial⟩

lemma matrixBound37 : Price 0xbef000bef 10 :=
  certified 9 [(0x3cf0003c0, 7), (0xaeb000aeb, 7), (0xb6d000b6d, 7)] ⟨matrixBound6, matrixBound25, matrixBound33, trivial⟩

lemma matrixBound38 : Price 0xbefbc0bef 13 :=
  certified 12 [(0xbefbc002f, 11), (0xbefbc0bc0, 11), (0x3cf3c03cf, 11), (0x9e79c09e7, 11), (0xaebac0aeb, 11), (0xb6db40b6d, 11), (0x3cf3c000f, 10), (0x9e79c09c0, 10), (0x2fbc0bef, 10), (0xbc0bc0bef, 10), (0xbef000bef, 10), (0x2db40b6d, 9), (0xac0ac0aeb, 9)] ⟨matrixBound5, matrixBound10, matrixBound11, matrixBound17, matrixBound26, matrixBound34, matrixBound4, matrixBound16, matrixBound35, matrixBound36, matrixBound37, matrixBound27, matrixBound18, trivial⟩

lemma matrixBound39 : Price 0x175d7000 8 :=
  certified 7 [] trivial

lemma matrixBound40 : Price 0x5c05d7000 8 :=
  certified 7 [] trivial

lemma matrixBound41 : Price 0x134d3000 7 :=
  certified 6 [] trivial

lemma matrixBound42 : Price 0x540555000 7 :=
  certified 6 [] trivial

lemma matrixBound43 : Price 0x5d75c0000 7 :=
  certified 6 [] trivial

lemma matrixBound44 : Price 0x1c71c7000 7 :=
  certified 6 [] trivial

lemma matrixBound45 : Price 0x5d75d7000 10 :=
  certified 9 [(0x175d7000, 8), (0x5c05d7000, 8), (0x134d3000, 7), (0x540555000, 7), (0x5d75c0000, 7), (0x1c71c7000, 7)] ⟨matrixBound39, matrixBound40, matrixBound41, matrixBound42, matrixBound43, matrixBound44, trivial⟩

lemma matrixBound46 : Price 0x7df7df000 11 :=
  certified 10 [(0x5d75d7000, 10)] ⟨matrixBound45, trivial⟩

lemma matrixBound47 : Price 0x5d75d7017 11 :=
  certified 10 [(0x5d75d7000, 10)] ⟨matrixBound45, trivial⟩

lemma matrixBound48 : Price 0x3cf00f 8 :=
  certified 7 [] trivial

lemma matrixBound49 : Price 0xb2cb00b 8 :=
  certified 7 [] trivial

lemma matrixBound50 : Price 0x2cb00b 7 :=
  certified 6 [] trivial

lemma matrixBound51 : Price 0x34d00d 7 :=
  certified 6 [] trivial

lemma matrixBound52 : Price 0xf00f00f 7 :=
  certified 6 [] trivial

lemma matrixBound53 : Price 0xf3cf000 7 :=
  certified 6 [] trivial

lemma matrixBound54 : Price 0x71c7007 7 :=
  certified 6 [] trivial

lemma matrixBound55 : Price 0xf3cf00f 10 :=
  certified 9 [(0x3cf00f, 8), (0xb2cb00b, 8), (0x2cb00b, 7), (0x34d00d, 7), (0xf00f00f, 7), (0xf3cf000, 7), (0x71c7007, 7)] ⟨matrixBound48, matrixBound49, matrixBound50, matrixBound51, matrixBound52, matrixBound53, matrixBound54, trivial⟩

lemma matrixBound56 : Price 0x6db01b 8 :=
  certified 7 [] trivial

lemma matrixBound57 : Price 0x1b6db000 8 :=
  certified 7 [] trivial

lemma matrixBound58 : Price 0x134d3013 8 :=
  certified 7 [] trivial

lemma matrixBound59 : Price 0x1b6db01b 10 :=
  certified 9 [(0x6db01b, 8), (0x1b6db000, 8), (0xb2cb00b, 8), (0x134d3013, 8)] ⟨matrixBound56, matrixBound57, matrixBound49, matrixBound58, trivial⟩

lemma matrixBound60 : Price 0x75d01d 8 :=
  certified 7 [] trivial

lemma matrixBound61 : Price 0x74075d000 8 :=
  certified 7 [] trivial

lemma matrixBound62 : Price 0x34034d00d 8 :=
  certified 7 [] trivial

lemma matrixBound63 : Price 0x540555015 8 :=
  certified 7 [] trivial

lemma matrixBound64 : Price 0x74075d01d 10 :=
  certified 9 [(0x75d01d, 8), (0x74075d000, 8), (0x34034d00d, 8), (0x540555015, 8)] ⟨matrixBound60, matrixBound61, matrixBound62, matrixBound63, trivial⟩

lemma matrixBound65 : Price 0x79e01e01e 8 :=
  certified 7 [] trivial

lemma matrixBound66 : Price 0x7df7df01f 13 :=
  certified 12 [(0x7df7df000, 11), (0x5d75d7017, 11), (0xf3cf00f, 10), (0x1b6db01b, 10), (0x74075d01d, 10), (0x3cf3c000f, 10), (0x79e01e01e, 8)] ⟨matrixBound46, matrixBound47, matrixBound55, matrixBound59, matrixBound64, matrixBound4, matrixBound65, trivial⟩

lemma matrixBound67 : Price 0xaeb02b 8 :=
  certified 7 [] trivial

lemma matrixBound68 : Price 0xaebac0 8 :=
  certified 7 [] trivial

lemma matrixBound69 : Price 0x2cb2cb 8 :=
  certified 7 [] trivial

lemma matrixBound70 : Price 0x8e38e3 8 :=
  certified 7 [] trivial

lemma matrixBound71 : Price 0xa69a69 8 :=
  certified 7 [] trivial

lemma matrixBound72 : Price 0x2cb2c0 7 :=
  certified 6 [] trivial

lemma matrixBound73 : Price 0x8e38c0 7 :=
  certified 6 [] trivial

lemma matrixBound74 : Price 0xa69a40 7 :=
  certified 6 [] trivial

lemma matrixBound75 : Price 0x2baeb 6 :=
  certified 5 [] trivial

lemma matrixBound76 : Price 0xaaaaaa 6 :=
  certified 5 [] trivial

lemma matrixBound77 : Price 0x238e3 5 :=
  certified 4 [] trivial

lemma matrixBound78 : Price 0xaebaeb 11 :=
  certified 10 [(0xac0aeb, 8), (0xaeb02b, 8), (0xaebac0, 8), (0x2cb2cb, 8), (0x8e38e3, 8), (0xa69a69, 8), (0xa40a69, 7), (0x2cb00b, 7), (0x2cb2c0, 7), (0x8e38c0, 7), (0xa69a40, 7), (0x2baeb, 6), (0xaaaaaa, 6), (0x238e3, 5)] ⟨matrixBound19, matrixBound67, matrixBound68, matrixBound69, matrixBound70, matrixBound71, matrixBound20, matrixBound50, matrixBound72, matrixBound73, matrixBound74, matrixBound75, matrixBound76, matrixBound77, trivial⟩

lemma matrixBound79 : Price 0xbefbef 12 :=
  certified 11 [(0xaebaeb, 11)] ⟨matrixBound78, trivial⟩

lemma matrixBound80 : Price 0xcf3cc0 8 :=
  certified 7 [] trivial

lemma matrixBound81 : Price 0x33033cc0 8 :=
  certified 7 [] trivial

lemma matrixBound82 : Price 0x33cf3000 8 :=
  certified 7 [] trivial

lemma matrixBound83 : Price 0x134d34c0 8 :=
  certified 7 [] trivial

lemma matrixBound84 : Price 0x238e38c0 8 :=
  certified 7 [] trivial

lemma matrixBound85 : Price 0x32cb2c80 8 :=
  certified 7 [] trivial

lemma matrixBound86 : Price 0x230238c0 7 :=
  certified 6 [] trivial

lemma matrixBound87 : Price 0x32032c80 7 :=
  certified 6 [] trivial

lemma matrixBound88 : Price 0x238e3000 7 :=
  certified 6 [] trivial

lemma matrixBound89 : Price 0x33cc0cc0 6 :=
  certified 5 [] trivial

lemma matrixBound90 : Price 0x31c71c40 6 :=
  certified 5 [] trivial

lemma matrixBound91 : Price 0x4d34c0 5 :=
  certified 4 [] trivial

lemma matrixBound92 : Price 0x33cf3cc0 11 :=
  certified 10 [(0xcf3cc0, 8), (0x33033cc0, 8), (0x33cf3000, 8), (0x134d34c0, 8), (0x238e38c0, 8), (0x32cb2c80, 8), (0x8e38c0, 7), (0x230238c0, 7), (0x32032c80, 7), (0x134d3000, 7), (0x238e3000, 7), (0x33cc0cc0, 6), (0x31c71c40, 6), (0x4d34c0, 5)] ⟨matrixBound80, matrixBound81, matrixBound82, matrixBound83, matrixBound84, matrixBound85, matrixBound73, matrixBound86, matrixBound87, matrixBound41, matrixBound88, matrixBound89, matrixBound90, matrixBound91, trivial⟩

lemma matrixBound93 : Price 0xd75d40 8 :=
  certified 7 [] trivial

lemma matrixBound94 : Price 0xd40035d40 8 :=
  certified 7 [] trivial

lemma matrixBound95 : Price 0xd40d75000 8 :=
  certified 7 [] trivial

lemma matrixBound96 : Price 0x540555540 8 :=
  certified 7 [] trivial

lemma matrixBound97 : Price 0x940965940 8 :=
  certified 7 [] trivial

lemma matrixBound98 : Price 0xd00d34d00 8 :=
  certified 7 [] trivial

lemma matrixBound99 : Price 0x965940 7 :=
  certified 6 [] trivial

lemma matrixBound100 : Price 0x940025940 7 :=
  certified 6 [] trivial

lemma matrixBound101 : Price 0xd00034d00 7 :=
  certified 6 [] trivial

lemma matrixBound102 : Price 0x940965000 7 :=
  certified 6 [] trivial

lemma matrixBound103 : Price 0xd40d40d40 6 :=
  certified 5 [] trivial

lemma matrixBound104 : Price 0xc40c71c40 6 :=
  certified 5 [] trivial

lemma matrixBound105 : Price 0x555540 5 :=
  certified 4 [] trivial

lemma matrixBound106 : Price 0xd40d75d40 11 :=
  certified 10 [(0xd75d40, 8), (0xd40035d40, 8), (0xd40d75000, 8), (0x540555540, 8), (0x940965940, 8), (0xd00d34d00, 8), (0x965940, 7), (0x940025940, 7), (0xd00034d00, 7), (0x540555000, 7), (0x940965000, 7), (0xd40d40d40, 6), (0xc40c71c40, 6), (0x555540, 5)] ⟨matrixBound93, matrixBound94, matrixBound95, matrixBound96, matrixBound97, matrixBound98, matrixBound99, matrixBound100, matrixBound101, matrixBound42, matrixBound102, matrixBound103, matrixBound104, matrixBound105, trivial⟩

lemma matrixBound107 : Price 0x36036d80 8 :=
  certified 7 [] trivial

lemma matrixBound108 : Price 0xd80036d80 8 :=
  certified 7 [] trivial

lemma matrixBound109 : Price 0xdb6000d80 7 :=
  certified 6 [] trivial

lemma matrixBound110 : Price 0x9a6026980 7 :=
  certified 6 [] trivial

lemma matrixBound111 : Price 0xdb6036d80 10 :=
  certified 9 [(0x36036d80, 8), (0xd80036d80, 8), (0x32032c80, 7), (0xd00034d00, 7), (0xdb6000d80, 7), (0x9a6026980, 7)] ⟨matrixBound107, matrixBound108, matrixBound87, matrixBound101, matrixBound109, matrixBound110, trivial⟩

lemma matrixBound112 : Price 0x79e000780 7 :=
  certified 6 [] trivial

lemma matrixBound113 : Price 0xeba000eba 7 :=
  certified 6 [] trivial

lemma matrixBound114 : Price 0xf3c000f3c 7 :=
  certified 6 [] trivial

lemma matrixBound115 : Price 0xfbe000fbe 10 :=
  certified 9 [(0x79e000780, 7), (0xeba000eba, 7), (0xf3c000f3c, 7)] ⟨matrixBound112, matrixBound113, matrixBound114, trivial⟩

lemma matrixBound116 : Price 0x3a03aeba 9 :=
  certified 8 [] trivial

lemma matrixBound117 : Price 0xf0003cf3c 9 :=
  certified 8 [] trivial

lemma matrixBound118 : Price 0xbae02e02e 8 :=
  certified 7 [] trivial

lemma matrixBound119 : Price 0xfbe03efbe 12 :=
  certified 11 [(0xdb6036d80, 10), (0xfbe000fbe, 10), (0x3a03aeba, 9), (0xf0003cf3c, 9), (0x79e01e01e, 8), (0xbae02e02e, 8)] ⟨matrixBound111, matrixBound115, matrixBound116, matrixBound117, matrixBound65, matrixBound118, trivial⟩

lemma matrixBound120 : Price 0xefbec0efb 12 :=
  certified 11 [(0xaebac0aeb, 11)] ⟨matrixBound26, trivial⟩

lemma matrixBound121 : Price 0xf7df40f7d 12 :=
  certified 11 [(0xb6db40b6d, 11)] ⟨matrixBound34, trivial⟩

lemma matrixBound122 : Price 0xfffffffff 16 :=
  certified 15 [(0xbefbc0bef, 13), (0x7df7df01f, 13), (0xbefbef, 12), (0x33cf3cc0, 11), (0xd40d75d40, 11), (0xfbe03efbe, 12), (0xefbec0efb, 12), (0xf7df40f7d, 12)] ⟨matrixBound38, matrixBound66, matrixBound79, matrixBound92, matrixBound106, matrixBound119, matrixBound120, matrixBound121, trivial⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Replaying the restriction certificates in the table-independent checker. -/
theorem lower_bound (C : Circuit) (mono : Monotone2 C)
    (rep : PEqualNP.Represents.Represents
      (fun (i j : Fin 6) => Nat.testBit 4344976887 (6*i.val+j.val)) C) :
    16 ≤ C.size :=
  circuit_lower_bound 4344976887 15 (by decide) matrixBound122 C mono rep

#print axioms lower_bound
end PEqualNP.SixBySixCircuitSearch.Example4344976887
