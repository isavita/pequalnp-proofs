import IndexedCases

namespace TableRestriction

open SynthesisBounds

def codesDescriptor (prices : List (Nat × Nat)) (code : Nat) : Descriptor :=
  let p := prices.getD (code % 1024) (0,0)
  (p.1,p.2,unpack 12 12 ((code >>> 10)+1))

def ruleBlock (bits n word : Nat) : List (Nat × Nat) :=
  (digits (bits+bits) n word).map fun v => (v % 2^bits, v >>> bits)

def verifiedPrices (tab : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p::ps => LowU true p.1 tab p.2 ∧ verifiedPrices tab ps

lemma price_member {tab : Nat} {ps : List (Nat × Nat)} (h : verifiedPrices tab ps) :
    ∀ p ∈ ps, LowU true p.1 tab p.2 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact h.1
    · exact ih h.2 p hm

def pricedRestrictions (Z tab : Nat) (ps : List (Nat × Nat)) : Bool :=
  ps.all (fun p => decide (p.1 ≤ full64) && (p.1 &&& Z == p.1) && !trivW true p.1 tab)

lemma restrictedBound {Z tab : Nat} {ps : List (Nat × Nat)} (base : verifiedPrices tab ps)
    (ok : pricedRestrictions Z tab ps = true) : RFSubOK true Z tab (ps.map Prod.fst) (ps.map Prod.snd) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    simp only [pricedRestrictions, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact ⟨⟨ok.1.1.1,ok.1.1.2,ok.1.2,base.1⟩, ih base.2 ok.2⟩

def rawCheck (tab z k mask pt : Nat) (flip : Bool) (ps : List (Nat × Nat)) : Bool :=
  let points := (List.range 64).filter (fun p => pt.testBit p)
  let zs := ps.map Prod.fst
  let hs := ps.map Prod.snd
  pricedRestrictions z tab ps && baseOK true flip z tab mask points zs hs &&
    checkLowU true z tab mask points zs hs k

lemma rawFloor {tab z k mask pt : Nat} {flip : Bool} {ps : List (Nat × Nat)} (v : verifiedPrices tab ps)
    (test : rawCheck tab z k mask pt flip ps = true) : LowU true z tab (k+1) := by
  simp only [rawCheck, Bool.and_eq_true] at test
  exact prove_lowU true flip z tab mask _ _ _ k test.1.2 (restrictedBound v test.1.1) test.2

end TableRestriction

