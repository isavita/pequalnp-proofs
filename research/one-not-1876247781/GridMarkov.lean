import GridSearch

namespace PEqualNP.Outside.V_meta_124687__k15

def Rises (p q w : ℕ) : Prop := w.testBit p = true → w.testBit q = true

def Ordered (p q : ℕ) (s : Finset ℕ) : Prop := ∀ w ∈ s, Rises p q w

private lemma ordered_add {p q a : ℕ} {S : Finset ℕ} (hS : Ordered p q S)
    (ha : Rises p q a) : Ordered p q (insert a S) := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | h
  · exact ha
  · exact hS _ h

private lemma binary_rises {p q a b z m : ℕ} (ha : Rises p q a) (hb : Rises p q b)
    (hz : z ∈ bopM m a b) : Rises p q z := by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).1 with rfl | hz
  · intro h
    simp only [Nat.testBit_land, Bool.and_eq_true] at h ⊢
    exact ⟨ha h.1, hb h.2⟩
  · have eq := Finset.mem_singleton.mp hz
    subst z
    intro h
    simp only [Nat.testBit_lor, Bool.or_eq_true] at h ⊢
    exact h.imp ha hb

private lemma ordered_binary {p q a b z m : ℕ} {S : Finset ℕ} (hs : Ordered p q S)
    (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ bopM m a b) : Ordered p q (insert z S) :=
  ordered_add hs (binary_rises (hs a ha) (hs b hb) hz)

lemma monotone_rises {m t p q k : ℕ} {S : Finset ℕ}
    (h : build (bopM m) (uopM m) t k 0 S) (hs : Ordered p q S) : Rises p q t := by
  induction k generalizing S with
  | zero => exact hs t h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, tail⟩ | ⟨u, hu, _⟩
    · exact ih skip hs
    · exact ih tail (ordered_binary hs ha hb hz)
    · omega

/-- A circuit with at most one inversion cannot decrease on both ends of a
four-point increasing chain of inputs. Only the two middle indices need mask bits. -/
lemma one_not_rises {m t p q r s k : ℕ} {S : Finset ℕ} (hq : m.testBit q = true)
    (hr : m.testBit r = true) (h : build (bopM m) (uopM m) t k 1 S)
    (hpq : Ordered p q S) (hqr : Ordered q r S) (hrs : Ordered r s S) :
    Rises p q t ∨ Rises r s t := by
  induction k generalizing S with
  | zero => exact Or.inl (hpq _ h)
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, tail⟩ | ⟨u, hu, a, ha, z, hz, tail⟩
    · exact ih skip hpq hqr hrs
    · exact ih tail (ordered_binary hpq ha hb hz) (ordered_binary hqr ha hb hz)
        (ordered_binary hrs ha hb hz)
    · have uu : u = 0 := by omega
      subst u
      have eq := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      subst z
      by_cases aq : a.testBit q = true
      · have ar := hqr _ ha aq
        right
        apply monotone_rises tail (ordered_add hrs ?_)
        intro h
        simp [Nat.testBit_xor, hr, ar] at h
      · left
        apply monotone_rises tail (ordered_add hpq ?_)
        intro _
        simpa [Nat.testBit_xor, hq] using Bool.eq_false_iff.mpr aq

lemma rule_out_two_drops {raw : List ℕ} {m t n k p q r s : ℕ} {state : St}
    (hq : m.testBit q = true) (hr : m.testBit r = true)
    (first : ¬ Rises p q t) (last : ¬ Rises r s t)
    (hpq : Ordered p q (state.ws.map W.tt).toFinset)
    (hqr : Ordered q r (state.ws.map W.tt).toFinset)
    (hrs : Ordered r s (state.ws.map W.tt).toFinset) :
    ¬ feasibleBranch raw m t [] n k 1 state := by
  rintro ⟨_, _, _, _, _, _, tr⟩
  have h := liveTrace_to_build (livePor_to_trace tr)
  exact (one_not_rises hq hr h hpq hqr hrs).elim first last

end PEqualNP.Outside.V_meta_124687__k15
