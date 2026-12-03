import PaidCircuit

namespace PaidCircuit
open SynthesisBounds

abbrev Tags (u v : Nat) (w : Nat) : Prop := w.testBit u = true → w.testBit v = true
def Ordered (S : Finset Nat) (u v : Nat) : Prop := ∀ w ∈ S, Tags u v w

lemma Live.card_bound {t S k n} (r : Live t S k n) : S.card ≤ k + 1 := by
  induction r with
  | done => simp
  | @binary D k n a b d _ _ used _ _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (insert b (D.erase (gate d a b)))
    have j := Finset.card_insert_le b (D.erase (gate d a b))
    omega
  | @invert D k n a used _ _ _ ih =>
    have e := Finset.card_erase_add_one used
    have h := Finset.card_insert_le a (D.erase (inv a))
    omega

lemma gate_tag {u v a b d : Nat} (hu : u < 64) (hv : v < 64) (hd : d < 2)
    (ha : Tags u v a) (hb : Tags u v b) : Tags u v (gate d a b) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · simpa only [Tags,gate,stepVal,normZ,Bool.false_eq_true,ite_false,opU,ite_true,decide_true,
      Nat.testBit_and,full64_tb u hu,full64_tb v hv,Bool.and_true,Bool.and_eq_true] using
      (fun h : a.testBit u = true ∧ b.testBit u = true => And.intro (ha h.1) (hb h.2))
  · simpa only [Tags,gate,stepVal,normZ,Bool.false_eq_true,ite_false,opU,one_ne_zero,ite_true,
      Nat.testBit_and,Nat.testBit_or,full64_tb u hu,full64_tb v hv,Bool.and_true,Bool.or_eq_true] using
      (fun h : a.testBit u = true ∨ b.testBit u = true => h.imp ha hb)

lemma neg_tag {u v a : Nat} (hu : u < 64) (hv : v < 64) (h : Tags v u a) : Tags u v (inv a) := by
  simp only [Tags,inv,testBit_xor_full hu,testBit_xor_full hv,Bool.not_eq_true'] at *
  cases eu : a.testBit u <;> cases ev : a.testBit v <;> simp_all

lemma binary_order {u v a b d} {D : Finset Nat} (hu : u < 64) (hv : v < 64) (hd : d<2)
    (o : Ordered (insert a (insert b (D.erase (gate d a b)))) u v) : Ordered D u v := by
  intro w hw
  by_cases same : w = gate d a b
  · rw [same]
    exact gate_tag hu hv hd (o a (by simp)) (o b (by simp))
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)))

lemma invert_order {u v a} {D : Finset Nat} (hu : u < 64) (hv : v < 64)
    (o : Ordered (insert a (D.erase (inv a))) u v) (back : Tags v u a) : Ordered D u v := by
  intro w hw
  by_cases same : w = inv a
  · exact same ▸ neg_tag hu hv back
  · exact o w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩))

lemma Live.equal_rows {t S k n} (r : Live t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (o : Ordered S u v) (o' : Ordered S v u) : Tags u v t ∧ Tags v u t := by
  induction r with
  | done => exact ⟨o t (by simp),o' t (by simp)⟩
  | binary a b d hd _ _ _ _ _ _ ih => exact ih (binary_order hu hv hd o) (binary_order hv hu hd o')
  | invert a _ _ _ _ ih =>
    exact ih (invert_order hu hv o (o' a (by simp))) (invert_order hv hu o' (o a (by simp)))

lemma Live.mono_rows {t S k n} (r : Live t S k n) {u v : Nat} (hu : u < 64) (hv : v < 64)
    (zero : n = 0) (o : Ordered S u v) : Tags u v t := by
  induction r with
  | done => exact o t (by simp)
  | binary a b d hd _ _ _ _ _ _ ih => exact ih zero (binary_order hu hv hd o)
  | invert => omega

lemma Live.one_inversion {t S k n} (r : Live t S k n) {p q u v : Nat}
    (hp : p < 64) (hq : q < 64) (hu : u < 64) (hv : v < 64)
    (bound : n ≤ 1) (o₁ : Ordered S p q) (o₂ : Ordered S q u) (o₃ : Ordered S u v) :
    Tags p q t ∨ Tags u v t := by
  induction r with
  | done => exact Or.inl (o₁ t (by simp))
  | binary a b d hd _ _ _ _ _ _ ih =>
    exact ih bound (binary_order hp hq hd o₁) (binary_order hq hu hd o₂) (binary_order hu hv hd o₃)
  | invert a _ _ _ rest _ =>
    by_cases m : a.testBit q = true
    · have up := o₂ a (by simp) m
      exact Or.inr (rest.mono_rows hu hv (by omega) (invert_order hu hv o₃ (fun _ => up)))
    · exact Or.inl (rest.mono_rows hp hq (by omega) (invert_order hp hq o₁ (fun h => (m h).elim)))

end PaidCircuit
