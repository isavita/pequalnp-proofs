import RootFamilies

namespace TableRestriction
open SynthesisBounds

def loose (Z budget : Nat) : Position → List Position
  | (state,o,la,lb,ld) =>
    state.flatMap fun a => state.flatMap fun b => (List.range 4).flatMap fun d =>
      kpList.filterMap fun k =>
        let c := stepVal true Z d a b
        let nxt := applyStep state a b c k.1 k.2
        if a < b ∧ !trivW true Z c = true ∧ c ∉ state ∧
          (o = 0 ∨ a = o ∨ b = o ∨ la < a ∨ (la = a ∧ (lb < b ∨ (lb = b ∧ ld < d)))) ∧
          nxt.length - 1 ≤ budget then some (nxt,c,a,b,d) else none

lemma loose_complete {Z tab budget : Nat} {p : Position} (hn : p.1 ≠ [normZ true Z tab])
    (children : ∀ q ∈ loose Z budget p, excluded Z tab budget q) : excluded Z tab (budget+1) p := by
  obtain ⟨s,o,la,lb,ld⟩ := p
  intro path hlen hp
  cases path with
  | nil => exact hn hp
  | cons gate tail =>
    rcases gate with ⟨a,b,d,ka,kb⟩
    obtain ⟨_,ha,hb,hab,hd,hnt,hnew,hprev,hr⟩ := hp
    let c := stepVal true Z d a b
    let nxt := applyStep s a b c ka kb
    have size : tail.length ≤ budget := by simpa using hlen
    have hc : nxt.length - 1 ≤ budget := (porSteps_len_bound hr).trans size
    have hk : (ka,kb) ∈ kpList := by cases ka <;> cases kb <;> decide
    apply children (nxt,c,a,b,d) _ tail size hr
    simp only [loose, List.mem_flatMap]
    refine ⟨a,ha,b,hb,d,List.mem_range.mpr hd,?_⟩
    exact List.mem_filterMap.mpr ⟨(ka,kb),hk,ite_eq_left ⟨hab,hnt,hnew,hprev,hc⟩⟩

def collision (Z tab code : Nat) (state : List Nat) : Bool :=
  let p := code % 64
  let q := code / 64
  Z.testBit p && Z.testBit q && tab.testBit p && !tab.testBit q && pairFail true state p q

lemma collision_sound {Z tab budget : Nat} {p : Position} {code : Nat} (hz : Z ≤ full64)
    (h : collision Z tab code p.1 = true) : excluded Z tab budget p := by
  rcases p with ⟨s,o,a,b,d⟩
  simp only [collision, Bool.and_eq_true, Bool.not_eq_true'] at h
  intro path _ hp
  exact porSteps_pairFail hz rfl h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 hp

/-- A zero keeps a successor. A positive code supplies two rows that its wires cannot distinguish. -/
def selectLive (Z tab : Nat) : List Position → List Nat → Option (List Position)
  | [], [] => some []
  | p::ps, code::codes =>
    if code = 0 then (selectLive Z tab ps codes).map (p :: ·)
    else if collision Z tab (code-1) p.1 then selectLive Z tab ps codes else none
  | _,_ => none

lemma select_sound {Z tab budget : Nat} (hz : Z ≤ full64) (ps : List Position) (hints : List Nat)
    {kept : List Position} (h : selectLive Z tab ps hints = some kept) :
    ∀ p ∈ ps, p ∈ kept ∨ excluded Z tab budget p := by
  induction ps generalizing hints kept with
  | nil => simp
  | cons hd tl ih =>
    cases hints with
    | nil => simp [selectLive] at h
    | cons c cs =>
      by_cases hc : c = 0
      · simp only [selectLive,hc,ite_true] at h
        cases tail : selectLive Z tab tl cs with
        | none => simp [tail] at h
        | some ks =>
          simp only [tail,Option.map_some,Option.some.injEq] at h
          subst kept
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inl List.mem_cons_self
          · exact (ih cs tail _ hm).imp (List.mem_cons_of_mem _) id
      · cases col : collision Z tab (c-1) hd.1 with
        | false => simp [selectLive,hc,col] at h
        | true =>
          simp [selectLive,hc,col] at h
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hm
          · exact Or.inr (collision_sound hz col)
          · exact ih cs h _ hm

def stepNumber (Z : Nat) (p : Position) (code : Nat) : Position :=
  let a := p.1.getD (code % 16) 0
  let b := p.1.getD (code / 16 % 16) 0
  let d := code / 256 % 4
  let c := stepVal true Z d a b
  (applyStep p.1 a b c (code.testBit 10) (code.testBit 11),c,a,b,d)

lemma joinSelected {Z tab k : Nat} {p : Position} {ps : List Position} {codes : List Nat}
    (hz : Z ≤ full64) (hn : p.1 ≠ [normZ true Z tab])
    (hs : selectLive Z tab (loose Z k p) codes = some ps)
    (checked : verifiedNodes Z tab k ps) : excluded Z tab (k+1) p := by
  apply loose_complete hn
  intro q hq
  exact (select_sound hz _ _ hs _ hq).elim (verified_at checked) id

end TableRestriction
