import PaidCircuit

namespace PaidCircuit
open SynthesisBounds

abbrev norm (R w : Nat) := normZ true R w
abbrev constant (R w : Nat) := trivW true R w
def charge (R w : Nat) : Nat := if constant R w then 1 else 0
def zeros (R : Nat) (S : Finset Nat) : Nat := ∑ w ∈ S, charge R w

lemma restricted_gate {R a b d : Nat} (hR : R ≤ full64) (hd : d < 2) :
    norm R (gate d a b) = stepVal true R d a b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hd) with rfl | rfl
  · exact normZ_and_full hR
  · exact normZ_and_full hR

lemma same_const {R a b : Nat} (hR : R ≤ full64) (h : norm R a = norm R b) :
    constant R a = constant R b := by
  exact (normZ_trivW true hR (w := a)).symm.trans ((congrArg (constant R) h).trans (normZ_trivW true hR (w := b)))

lemma zero_insert (R w : Nat) (D : Finset Nat) :
    zeros R (insert w D) ≤ zeros R D + charge R w := by
  by_cases hw : w ∈ D
  · rw [Finset.insert_eq_of_mem hw]
    omega
  · simp only [zeros,Finset.sum_insert hw,Nat.add_comm,Nat.le_refl]

lemma zero_erase {R w : Nat} {D : Finset Nat} (used : w ∈ D) :
    zeros R (D.erase w) + charge R w = zeros R D := by
  exact Finset.sum_erase_add _ _ used

lemma zero_pair {R c a b : Nat} {D : Finset Nat} (used : c ∈ D) :
    zeros R (insert a (insert b (D.erase c))) + charge R c ≤ zeros R D + charge R a + charge R b := by
  have h₁ := zero_insert R a (insert b (D.erase c))
  have h₂ := zero_insert R b (D.erase c)
  have h₃ := zero_erase (R := R) used
  omega

lemma projection {t k n R : Nat} (hR : R ≤ full64) (ht : constant R t = false)
    {live : Finset Nat} (run : Live t live k n) (pool : List Nat)
    (covers : ∀ w ∈ live, constant R w = false → norm R w ∈ pool) :
    ∃ p, p.length + zeros R live ≤ k ∧ ValidProg true R pool p (norm R t) := by
  induction run generalizing pool with
  | done =>
    exact ⟨[],by simp [zeros,charge,ht],covers t (by simp) ht⟩
  | @invert D k n a used _ _ _ ih =>
    have eq := normZ_xor_full (u := true) (Z := R) (w := a) hR rfl
    have ec := same_const hR eq
    have priced : charge R (inv a) = charge R a := by simp only [charge,ec]
    have z₁ := zero_insert R a (D.erase (inv a))
    have z₂ := zero_erase (R := R) used
    obtain ⟨p,plen,prog⟩ := ih pool (by
      intro w hw wn
      by_cases same : w = inv a
      · subst w
        rw [show norm R (inv a) = norm R a from eq]
        exact covers a (by simp) (ec.symm.trans wn)
      · exact covers w (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨same,hw⟩)) wn)
    exact ⟨p,by omega,prog⟩
  | @binary D k n a b d op _ used _ _ _ _ ih =>
    let c := gate d a b
    have projected : norm R c = stepVal true R d a b := restricted_gate hR op
    have opr : d < opsCount true := by change d < 4; omega
    have old (w : Nat) (hw : w ∈ D) (fresh : w ≠ c) (hwnt : constant R w = false) : norm R w ∈ pool :=
      covers w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fresh,hw⟩))) hwnt
    have z := zero_pair (R := R) (a := a) (b := b) used
    change _ + charge R c ≤ _ at z
    by_cases frozen : constant R a = true ∨ constant R b = true
    · have tri := stepVal_triv_in hR opr frozen
      have choice : constant R c = true ∨ norm R c = norm R a ∨ norm R c = norm R b := by
        rcases tri with tc | ca | cb
        · left
          exact (normZ_trivW true hR (w := c)).symm.trans ((congrArg (constant R) projected).trans tc)
        · right; left
          exact projected.trans ((normZ_stepVal hR).symm.trans ((eqZ_iff true hR).mp ca))
        · right; right
          exact projected.trans ((normZ_stepVal hR).symm.trans ((eqZ_iff true hR).mp cb))
      have cz : charge R a + charge R b ≤ charge R c + 1 := by
        rcases choice with sc | sa | sb
        · unfold charge
          rw [sc]
          cases constant R a <;> cases constant R b <;> decide
        · have ca := same_const hR sa
          unfold charge
          rw [ca]
          cases constant R a <;> cases constant R b <;> decide
        · have cb := same_const hR sb
          unfold charge
          rw [cb]
          cases constant R a <;> cases constant R b <;> decide
      obtain ⟨p,plen,prog⟩ := ih pool (by
        intro w hw wn
        by_cases same : w = c
        · subst w
          rcases choice with q | q | q
          · exact Bool.noConfusion (q.symm.trans wn)
          · rw [q]
            exact covers a (by simp) ((same_const hR q).symm.trans wn)
          · rw [q]
            exact covers b (by simp) ((same_const hR q).symm.trans wn)
        · exact old w hw same wn)
      exact ⟨p,by omega,prog⟩
    · have az : constant R a = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inl h))
      have bz : constant R b = false := Bool.eq_false_iff.mpr (fun h => frozen (Or.inr h))
      have za : charge R a = 0 := by simp [charge,az]
      have zb : charge R b = 0 := by simp [charge,bz]
      obtain ⟨e,he,heq⟩ := stepVal_norm_inputs hR hR (Nat.and_self R) opr (a := a) (b := b)
      let x := norm R a
      let y := norm R b
      have normC : norm R c = stepVal true R e x y := projected.trans heq
      obtain ⟨p,plen,prog⟩ := ih (norm R c :: pool) (by
        intro w hw wn
        by_cases same : w = c
        · rw [same]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (old w hw same wn))
      refine ⟨(x,y,e) :: p, by simp only [List.length_cons]; omega, ?_⟩
      exact ⟨covers a (by simp) az,covers b (by simp) bz,he,normC ▸ prog⟩

end PaidCircuit
