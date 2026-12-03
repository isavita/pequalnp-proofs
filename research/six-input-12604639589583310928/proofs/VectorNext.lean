import PackedPairs

namespace TableRestriction

open SynthesisBounds

lemma wireOfCovered {ws : List Nat} {i : Nat} (h : (coveredPairs ws).testBit i = true) :
    ∃ w ∈ ws, (distinctPairs w).testBit i = true := by
  induction ws with
  | nil => simp [coveredPairs] at h
  | cons a tl ih =>
    simp only [coveredPairs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨w,hm,hw⟩ := ih ht
      exact ⟨w, List.mem_cons_of_mem _ hm, hw⟩

def restBits (ws : List Nat) (a b : Nat) : Nat :=
  coveredPairs (ws.filter (fun w => w != a && w != b))

def mergeBits (base va vb : Nat) (ka kb : Bool) : Nat :=
  (base ||| (if ka then va else 0)) ||| (if kb then vb else 0)

lemma merged_of_covered {ws : List Nat} {a b c i : Nat} {ka kb : Bool}
    (h : (coveredPairs (applyStep ws a b c ka kb)).testBit i = true) :
    (mergeBits (restBits ws a b ||| distinctPairs c) (distinctPairs a) (distinctPairs b) ka kb).testBit i = true := by
  obtain ⟨x,hx,hb⟩ := wireOfCovered h
  simp only [mergeBits, Nat.testBit_or, Bool.or_eq_true]
  rcases mem_applyStep.mp hx with rfl | ⟨hm,ha,hc⟩
  · exact Or.inl (Or.inl (Or.inr hb))
  · by_cases e : x = a
    · subst x
      have hk : ka = true := ha.resolve_left (by simp)
      exact Or.inl (Or.inr (by simpa [hk] using hb))
    · by_cases g : x = b
      · subst x
        have hk : kb = true := hc.resolve_left (by simp)
        exact Or.inr (by simpa [hk] using hb)
      · exact Or.inl (Or.inl (Or.inl (memberPairs (List.mem_filter.mpr ⟨hm, by simp [e,g]⟩) hb)))

lemma merged_mask {Z tab o la lb ld : Nat} {ws : List Nat} {a b c : Nat} {ka kb : Bool}
    {path} (hz : Z ≤ full64)
    (hp : PORSteps true Z (normZ true Z tab) o la lb ld (applyStep ws a b c ka kb) path) :
    opposing Z tab &&& mergeBits (restBits ws a b ||| distinctPairs c)
      (distinctPairs a) (distinctPairs b) ka kb = opposing Z tab := by
  have he := separated_by_por hz hp
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hbit : (opposing Z tab).testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    apply merged_of_covered
    have v := congrArg (fun n : Nat => n.testBit i) he
    simpa only [Nat.testBit_and, hbit, Bool.true_and] using v

def vectorNext (Z tab budget : Nat) : Position → List Position
  | (state, o, la, lb, ld) =>
    let mask := opposing Z tab
    state.flatMap fun a =>
      let va := distinctPairs a
      state.flatMap fun b =>
        if a < b then
          let vb := distinctPairs b
          let rest := restBits state a b
          (List.range 4).flatMap fun d =>
            let c := stepVal true Z d a b
            if !trivW true Z c = true ∧ c ∉ state ∧
                (o = 0 ∨ a = o ∨ b = o ∨ la < a ∨ (la = a ∧ (lb < b ∨ (lb = b ∧ ld < d)))) then
              let base := rest ||| distinctPairs c
              kpList.filterMap fun k =>
                let nxt := applyStep state a b c k.1 k.2
                if nxt.length - 1 ≤ budget ∧ mask &&& mergeBits base va vb k.1 k.2 = mask
                  then some (nxt,c,a,b,d) else none
            else []
        else []

lemma vector_complete {Z tab budget : Nat} {p : Position} (hz : Z ≤ full64)
    (hn : p.1 ≠ [normZ true Z tab])
    (children : ∀ q ∈ vectorNext Z tab budget p, excluded Z tab budget q) : excluded Z tab (budget+1) p := by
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
    simp only [vectorNext, List.mem_flatMap]
    refine ⟨a,ha,b,hb,?_⟩
    simp only [hab, ite_true, List.mem_flatMap]
    refine ⟨d,List.mem_range.mpr hd,?_⟩
    rw [if_pos ⟨hnt,hnew,hprev⟩]
    exact List.mem_filterMap.mpr ⟨(ka,kb),hk,ite_eq_left ⟨hc,merged_mask hz hr⟩⟩

lemma joinVector {Z tab k : Nat} {p : Position} {ps : List Position}
    (hz : Z ≤ full64) (hn : p.1 ≠ [normZ true Z tab])
    (hs : vectorNext Z tab k p = ps) (checked : verifiedNodes Z tab k ps) :
    excluded Z tab (k+1) p := by
  apply vector_complete hz hn
  intro q hq
  exact verified_at checked (hs ▸ hq)

end TableRestriction

