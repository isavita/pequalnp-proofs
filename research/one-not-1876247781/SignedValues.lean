import TightSigned
import GridReadOncePairs

namespace PEqualNP.Outside.V_meta_124687__k15.Signed

open PEqualNP.ReadOncePairs

def evaluate {s : Finset ℕ} (f : Formula ℕ s) (input : ℕ → Bool) : Bool :=
  match f with
  | .var x => input x
  | .meet a b _ => evaluate a input && evaluate b input
  | .join a b _ => evaluate a input || evaluate b input

private theorem evaluate_agree {s : Finset ℕ} (f : Formula ℕ s) {x y : ℕ → Bool}
    (onSupport : ∀ w ∈ s, x w = y w) : evaluate f x = evaluate f y := by
  induction f with
  | var w => exact onSupport w (by simp)
  | meet a b unused ihl ihr =>
    exact congrArg₂ (· && ·) (ihl fun w h => onSupport w (Finset.mem_union_left _ h))
      (ihr fun w h => onSupport w (Finset.mem_union_right _ h))
  | join a b unused ihl ihr =>
    exact congrArg₂ (· || ·) (ihl fun w h => onSupport w (Finset.mem_union_left _ h))
      (ihr fun w h => onSupport w (Finset.mem_union_right _ h))

/-- Every inversion in a read-once tree can be moved to its leaves. Different
input labels keep independent signs even if their signed truth tables coincide. -/
theorem push_negations {m z : ℕ} {s : Finset ℕ} (tree : Tree (bopM m) (uopM m) s z) (flip : Bool) :
    ∃ (sign : ℕ → Bool) (f : Formula ℕ s), ∀ i, m.testBit i = true →
      evaluate f (fun w => w.testBit i != sign w) = (z.testBit i != flip) := by
  induction tree generalizing flip with
  | leaf w =>
    exact ⟨fun _ => flip, .var w, fun _ _ => rfl⟩
  | @unary supp x z child hop ih =>
    obtain ⟨sign,f,hf⟩ := ih (!flip)
    refine ⟨sign,f,fun i hi => ?_⟩
    have he := (Finset.mem_singleton.mp (Finset.mem_filter.mp hop).1)
    rw [hf i hi, he, Nat.testBit_xor, hi]
    cases x.testBit i <;> cases flip <;> rfl
  | @binary l r a b z left right disjoint hop ihl ihr =>
    obtain ⟨signL,f,ef⟩ := ihl flip
    obtain ⟨signR,g,eg⟩ := ihr flip
    let sign (w : ℕ) := if w ∈ l then signL w else signR w
    have hf (i) (hi : m.testBit i = true) :
        evaluate f (fun w => w.testBit i != sign w) = (a.testBit i != flip) := by
      apply Eq.trans (evaluate_agree f (y := fun w => w.testBit i != signL w) ?_) (ef i hi)
      intro w hw; simp [sign,hw]
    have hg (i) (hi : m.testBit i = true) :
        evaluate g (fun w => w.testBit i != sign w) = (b.testBit i != flip) := by
      apply Eq.trans (evaluate_agree g (y := fun w => w.testBit i != signR w) ?_) (eg i hi)
      intro w hw
      have notLeft : w ∉ l := fun h => Finset.disjoint_left.mp disjoint h hw
      simp [sign,notLeft]
    have ops := (Finset.mem_filter.mp hop).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at ops
    rcases ops with rfl | rfl <;> cases flip
    · exact ⟨sign,.meet f g disjoint,fun i hi => by simp [evaluate,hf i hi,hg i hi]⟩
    · refine ⟨sign,.join f g disjoint,fun i hi => ?_⟩
      simp only [evaluate,hf i hi,hg i hi,Nat.testBit_land]
      cases a.testBit i <;> cases b.testBit i <;> rfl
    · exact ⟨sign,.join f g disjoint,fun i hi => by simp [evaluate,hf i hi,hg i hi]⟩
    · refine ⟨sign,.meet f g disjoint,fun i hi => ?_⟩
      simp only [evaluate,hf i hi,hg i hi,Nat.testBit_lor]
      cases a.testBit i <;> cases b.testBit i <;> rfl

theorem read_once_signed_at_one_extra_gate {m z nu k : ℕ} {s : Finset ℕ} {zs : List ℕ}
    (trace : liveTrace (bopM m) (uopM m) z nu zs s) (length : zs.length ≤ k) (tight : s.card = k)
    (requires : ¬ build (bopM m) (uopM m) z k 0 s) :
    ∃ (sign : ℕ → Bool) (f : Formula ℕ s), ∀ i, m.testBit i = true →
      evaluate f (fun w => w.testBit i != sign w) = z.testBit i := by
  simpa using push_negations (tree_if_negation_required trace length tight requires) false

end PEqualNP.Outside.V_meta_124687__k15.Signed
