import SynthesisBounds

namespace PaidCircuit
open SynthesisBounds PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev wire (v : Nat) := normZ false full64 v
abbrev inv (v : Nat) := v ^^^ full64
abbrev gate (d a b : Nat) := stepVal false full64 d a b

inductive Live (t : Nat) : Finset Nat → Nat → Nat → Prop where
  | done : Live t {t} 0 0
  | binary {D : Finset Nat} {k n : Nat} (a b d : Nat) (op : d < 2) (diff : a ≠ b)
      (used : gate d a b ∈ D) (freshA : gate d a b ≠ a) (freshB : gate d a b ≠ b)
      (proper : trivW false full64 (gate d a b) = false) (rest : Live t D k n) :
      Live t (insert a (insert b (D.erase (gate d a b)))) (k+1) n
  | invert {D : Finset Nat} {k n : Nat} (a : Nat) (used : inv a ∈ D)
      (fresh : inv a ≠ a) (proper : trivW false full64 (inv a) = false)
      (rest : Live t D k n) : Live t (insert a (D.erase (inv a))) k (n+1)

def Can (t : Nat) (pool : List Nat) (bins negs : Nat) : Prop :=
  ∃ (S : Finset Nat) (k n : Nat), S ⊆ pool.toFinset ∧ k ≤ bins ∧ n ≤ negs ∧ Live t S k n

lemma can_mono {t k n B N pool} (h : Can t pool k n) (hk : k ≤ B) (hn : n ≤ N) :
    Can t pool B N := by
  obtain ⟨S,x,y,hs,hx,hy,r⟩ := h
  exact ⟨S,x,y,hs,hx.trans hk,hy.trans hn,r⟩

lemma erase_in_pool {D : Finset Nat} {c : Nat} {pool : List Nat} (h : D ⊆ (c::pool).toFinset) :
    D.erase c ⊆ pool.toFinset := by
  intro x hx
  have m := h (Finset.mem_of_mem_erase hx)
  simp only [List.toFinset_cons,Finset.mem_insert] at m
  exact m.resolve_left (Finset.ne_of_mem_erase hx)

lemma can_prior {t k n pool c} (h : Can t (c :: pool) k n) (hc : c ∈ pool) : Can t pool k n := by
  simpa only [Can,List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr hc)] using h

lemma same_input {d a : Nat} (hd : d < 2) (fixed : wire a = a) : gate d a a = a := by
  rcases Nat.lt_succ_iff.mp hd |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h | h
  · simpa [h,stepVal,opU] using fixed
  · simpa [h,stepVal,opU] using fixed

lemma can_binary {t k n pool a b d} (ha : a ∈ pool) (hb : b ∈ pool) (hd : d < 2)
    (fixed : wire a = a) (fresh : gate d a b ∉ pool) (proper : trivW false full64 (gate d a b) = false)
    (h : Can t (gate d a b :: pool) k n) : Can t pool (k+1) n := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : gate d a b ∈ S
  · have da : gate d a b ≠ a := fun h => fresh (h.symm ▸ ha)
    have db : gate d a b ≠ b := fun h => fresh (h.symm ▸ hb)
    have ab : a ≠ b := by
      rintro rfl
      exact da (same_input hd fixed)
    exact ⟨_,x+1,y,Finset.insert_subset (List.mem_toFinset.mpr ha)
      (Finset.insert_subset (List.mem_toFinset.mpr hb) (erase_in_pool hs)),
      by omega,hy,.binary _ _ _ hd ab used da db proper run⟩
  · have he := erase_in_pool hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,by omega,hy,run⟩

lemma can_invert {t k n pool a} (ha : a ∈ pool) (fresh : inv a ∉ pool)
    (proper : trivW false full64 (inv a) = false) (h : Can t (inv a :: pool) k n) :
    Can t pool k (n+1) := by
  obtain ⟨S,x,y,hs,hx,hy,run⟩ := h
  by_cases used : inv a ∈ S
  · have da : inv a ≠ a := fun h => fresh (h.symm ▸ ha)
    exact ⟨_,x,y+1,Finset.insert_subset (List.mem_toFinset.mpr ha) (erase_in_pool hs),
      hx,by omega,.invert _ used da proper run⟩
  · have he := erase_in_pool hs
    rw [Finset.erase_eq_of_notMem used] at he
    exact ⟨S,x,y,he,hx,by omega,run⟩

lemma wire_idem (w : Nat) : wire (wire w) = wire w := normZ_idem false (Nat.le_refl _) (Nat.and_self _)

lemma neg_wire (w : Nat) : wire (inv w) = inv (wire w) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [wire,inv,normZ,Bool.false_eq_true,↓reduceIte,Nat.testBit_xor,Nat.testBit_and]
  cases full64.testBit i <;> cases w.testBit i <;> rfl

lemma neg_triv (w : Nat) : trivW false full64 (inv w) = trivW false full64 w := by
  have h := normZ_xor_full (w := w) (u := true) (Z := full64) (Nat.le_refl _) rfl
  have ht := congrArg (trivW true full64) h
  change trivW true full64 (w ^^^ full64) = trivW true full64 w
  simpa only [normZ_trivW true (Nat.le_refl full64)] using ht

lemma forced_table {C : Circuit} {tab : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x) :
    wire ((evalWiresNat C.gates varTabs).getD C.output 0) = wire tab := by
  have hbit : ((evalWiresNat C.gates varTabs).getD C.output 0) &&& full64 = tab &&& full64 := by
    apply Nat.eq_of_testBit_eq; intro p
    rcases Nat.lt_or_ge p 64 with hp | hp
    · rw [testBit_and_full hp, testBit_and_full hp]
      have hev := evalWiresNat_getD_bit C legal varTabs C.output p hp
      have hcmp := computes (row6 p)
      unfold Circuit.eval fOf at hcmp
      rw [row6_ti ⟨p, hp⟩] at hcmp
      have hrm : varTabs.map (fun w => w.testBit p) = List.ofFn (row6 p) := by
        have hvl : varTabs.length = 6 := by decide
        apply List.ext_getElem
        · simp [hvl]
        · intro j hj1 hj2
          have hjv : j < varTabs.length := by simp at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_ofFn, row6]
          have hge : varTabs[j] = varTabs.getD j 0 := by simp [List.getD, hjv]
          rw [hge]
      rw [hrm] at hev
      exact hev.trans hcmp
    · have hf64 : full64 < 2 ^ 64 := by rw [full64_eq]; omega
      have hfp : full64.testBit p = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hf64 (Nat.pow_le_pow_right (by decide) hp))
      simp [Nat.testBit_and, hfp]
  exact hbit

def Available (pool : List Nat) (v : Nat) : Prop := trivW false full64 v = true ∨ wire v ∈ pool

lemma available_at {ws pool : List Nat} (h : ∀ w ∈ ws, Available pool w) (i : Nat) :
    Available pool (ws.getD i 0) := by
  cases e : ws[i]? with
  | none => left; simp [List.getD,e,trivW]
  | some w => simpa only [List.getD,e,Option.getD_some] using h w (List.mem_of_getElem? e)

lemma available_cons {pool w a} (h : Available pool w) : Available (a::pool) w :=
  h.imp_right (List.mem_cons_of_mem _)

lemma compile_fold (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (ws pool : List Nat), (∀ w ∈ ws, Available pool w) → (∀ w ∈ pool, wire w = w) →
      ∀ i t, wire ((evalWiresNat gs ws).getD i 0) = t → trivW false full64 t = false →
        Can t pool (gs.countP (fun g => !isNotG g)) (gs.countP isNotG) := by
  induction gs with
  | nil =>
    intro ws pool avail _ i t eq proper
    change wire (ws.getD i 0) = t at eq
    rcases available_at avail i with ht | hm
    · have fixed := normZ_trivW false (w := ws.getD i 0) (Nat.le_refl full64)
      rw [← eq] at proper
      exact Bool.noConfusion (ht.symm.trans (fixed.symm.trans proper))
    · exact ⟨{t},0,0,Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr (eq ▸ hm)),by simp,by simp,.done⟩
  | cons g rest ih =>
    intro ws pool avail fixed i t eq proper
    have hg := legal g (by simp)
    have hr : ∀ q ∈ rest, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q h => legal q (List.mem_cons_of_mem _ h)
    let v := evalGateNat g ws
    have next (P : List Nat) (old : ∀ w ∈ ws, Available P w)
        (new : Available P v) (fix : ∀ w ∈ P, wire w = w) :
        Can t P (rest.countP (fun q => !isNotG q)) (rest.countP isNotG) := by
      apply ih hr (ws ++ [v]) P _ fix i t eq proper
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact old w hw
      · simpa only [List.mem_singleton.mp hw] using new
    have skip (ok : Available pool v) : Can t pool
        ((g :: rest).countP fun q => !isNotG q) ((g :: rest).countP isNotG) := by
      apply can_mono (next pool avail ok fixed) <;> simp only [List.countP_cons] <;> split <;> omega
    by_cases ht : trivW false full64 v = true
    · exact skip (Or.inl ht)
    by_cases hm : wire v ∈ pool
    · exact skip (Or.inr hm)
    have fv : trivW false full64 (wire v) = false := by
      rw [normZ_trivW false (Nat.le_refl full64)]
      exact Bool.eq_false_iff.mpr ht
    have expand := next (wire v :: pool) (fun w h => available_cons (avail w h))
      (Or.inr List.mem_cons_self) (fun w h => (List.mem_cons.mp h).elim
        (fun e => e ▸ wire_idem v) (fixed w))
    cases hn : isNotG g with
    | false =>
      obtain h | h | ⟨_,a,ha,b,hb,d,hd,eqv⟩ := evalGateNat_step false g hg.1 hg.2 (fun _ => hn) ws pool
        (available_at avail)
      · exact (ht h).elim
      · exact (hm h).elim
      · change wire v = gate d a b at eqv
        rw [eqv] at expand hm fv
        have ok := can_binary ha hb hd (fixed a ha) hm fv expand
        simpa only [List.countP_cons,hn,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok
    | true =>
      have go : g.op = .not := by cases z : g.op <;> simp_all [isNotG]
      cases es : g.inputs with
      | nil =>
        exact (ht (by simp [v,evalGateNat,go,es,trivW])).elim
      | cons j restInputs =>
        have ev : v = inv (ws.getD j 0) := by simp [v,inv,evalGateNat,go,es]
        have eqv : wire v = inv (wire (ws.getD j 0)) := ev ▸ neg_wire _
        rcases available_at avail j with h | h
        · exact (ht (ev ▸ (neg_triv _).trans h)).elim
        · rw [eqv] at expand hm fv
          have ok := can_invert h hm fv expand
          simpa only [List.countP_cons,hn,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] using ok

lemma circuit_live {C : Circuit} {t : Nat} (legal : FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x)
    (fixed : wire t = t) (proper : trivW false full64 t = false) :
    Can t varTabs (C.gates.countP (fun g => !isNotG g)) (C.gates.countP isNotG) := by
  apply compile_fold C.gates legal varTabs varTabs _ _ C.output t ((forced_table legal computes).trans fixed) proper
  · intro w hw
    right
    have : ∀ a ∈ varTabs, wire a = a := by decide +kernel
    rwa [this w hw]
  · decide +kernel

end PaidCircuit
