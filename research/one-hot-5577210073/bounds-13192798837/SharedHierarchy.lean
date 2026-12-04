import SharedSignal

namespace PEqualNP.Outside.V_meta_125004_aux.SharedSignal

/-- At each level a disjoint group of inputs contributes one increasing
signal. A later signal may also read earlier signals in increasing polarity. -/
def hierarchy : Nat → Nat → Nat → Finset Nat → List Nat → Prop
  | 0,m,t,s,known =>
    ∃ sign : Nat → Bool, ∀ p q, m.testBit p = true → m.testBit q = true →
      (∀ w ∈ known, w.testBit p = w.testBit q) →
      (∀ w ∈ s, oriented (sign w) w p q) → rises t p q
  | n+1,m,t,s,known =>
    ∃ (g : Nat → Bool) (u : Nat),
      (∀ p q, m.testBit p = true → m.testBit q = true →
        (∀ w ∈ known, rises w p q) → (∀ w ∈ s, g w = true → rises w p q) → rises u p q) ∧
      hierarchy n m t (s.filter (fun w => g w = false)) (u::known)

private theorem eqDir {w p q : Nat} (h : w.testBit p = w.testBit q) (dir : Bool) :
    oriented dir w p q := by cases dir <;> simp [oriented,rises,h]

private theorem binDir {m a b z p q : Nat} (hz : z ∈ a9 m a b) (d : Bool)
    (ha : oriented d a p q) (hb : oriented d b p q) : oriented d z p q := by
  cases d <;> intro bad <;> exact (t6 m _ _ a b z hz bad).elim ha hb

private theorem transport {m t : Nat} {n : Nat} {src dst : Finset Nat} {prev extra : List Nat}
    (f : Nat → Nat)
    (lift : ∀ y ∈ dst, ∀ d p q, (∀ v ∈ extra, oriented d v p q) →
      (∀ x ∈ src, f x = y → oriented d x p q) → oriented d y p q)
    (h : hierarchy n m t dst prev) : hierarchy n m t src (prev ++ extra) := by
  induction n generalizing src dst prev with
  | zero =>
    obtain ⟨sign,use⟩ := h
    refine ⟨fun x => sign (f x),?_⟩
    intro p q hp hq same o
    apply use p q hp hq (fun w hw => same w (List.mem_append_left _ hw))
    intro y hy
    apply lift y hy (sign y) p q (fun v hv => eqDir (same v (List.mem_append_right _ hv)) _)
    intro x hx eq
    simpa [eq] using o x hx
  | succ n ih =>
    obtain ⟨g,u,source,tail⟩ := h
    refine ⟨fun x => g (f x),u,?_,?_⟩
    · intro p q hp hq known o
      apply source p q hp hq (fun w hw => known w (List.mem_append_left _ hw))
      intro y hy gy
      exact lift y hy true p q (fun v hv => known v (List.mem_append_right _ hv))
        (fun x hx same => o x hx (by simpa only [same] using gy))
    · apply ih _ tail
      intro y hy d p q previous o
      obtain ⟨yold,yg⟩ := Finset.mem_filter.mp hy
      apply lift y yold d p q previous
      intro x hx ex
      exact o x (Finset.mem_filter.mpr ⟨hx,by simpa only [ex] using yg⟩) ex

private theorem moreKnown {m t s prev more : _} {n : Nat} (inc : ∀ w ∈ prev, w ∈ more)
    (h : hierarchy n m t s prev) : hierarchy n m t s more := by
  induction n generalizing s prev more with
  | zero =>
    obtain ⟨d,use⟩ := h
    exact ⟨d,fun p q hp hq eq => use p q hp hq (fun v hv => eq v (inc v hv))⟩
  | succ n ih =>
    obtain ⟨g,u,source,tail⟩ := h
    refine ⟨g,u,fun p q hp hq ord => source p q hp hq (fun v hv => ord v (inc v hv)),ih ?_ tail⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | old
    · simp
    · exact List.mem_cons_of_mem _ (inc _ old)

private theorem pad {m t s prev n} (h : hierarchy n m t s prev) : hierarchy (n+1) m t s prev := by
  refine ⟨fun _ => false,0,?_,?_⟩
  · simp [rises]
  · simpa using moreKnown (more := 0::prev) (fun _ h => List.mem_cons_of_mem _ h) h

private theorem extend {m t s prev n k} (h : hierarchy n m t s prev) (le : n ≤ k) :
    hierarchy k m t s prev := by
  induction le with
  | refl => exact h
  | step _ ih => exact pad ih

private theorem ofSingle {m t s} (h : HasSharedSignal m t s) : hierarchy 1 m t s [] := by
  obtain ⟨g,sign,u,source,use⟩ := h
  refine ⟨g,u,fun p q hp hq _ => source p q hp hq,sign,?_⟩
  intro p q hp hq known o
  exact use p q hp hq (known u (by simp)) (fun w hw hgroup => o w (Finset.mem_filter.mpr ⟨hw,hgroup⟩))

private theorem ofUnate {m t s} (n : Nat) (prev : List Nat) (h : UnateOn m t s) :
    hierarchy n m t s prev := by
  obtain ⟨sign,use⟩ := h
  exact extend (n := 0) ⟨sign,fun p q hp hq _ => use p q hp hq⟩ (Nat.zero_le _)

private theorem remember {m t s w n prev} (hw : w ∈ s) (h : hierarchy n m t (s.erase w) (w::prev)) :
    hierarchy (n+1) m t s prev := by
  refine ⟨fun x => decide (x=w),w,fun _ _ _ _ _ o => o w hw (by simp),?_⟩
  simpa only [decide_eq_false_iff_not,←Finset.filter_ne'] using h

private theorem budget {s r : Finset Nat} {a b z} (hab : a ≠ b)
    (hs : s = {a,b} ∪ r) (fresh : z ∉ s) :
    (insert z r).card + 1 = s.card + (({a,b} : Finset Nat) ∩ r).card := by
  have hz : z ∉ r := fun h => fresh (hs ▸ Finset.mem_union_right _ h)
  rw [Finset.card_insert_of_notMem hz, hs]
  have h := Finset.card_union_add_card_inter ({a,b} : Finset Nat) r
  rw [Finset.card_pair hab] at h
  omega

private theorem neither {m t n s r a b z} (hs : s = {a,b} ∪ r) (hz : z ∈ a9 m a b)
    (na : a ∉ r) (nb : b ∉ r) (h : hierarchy n m t (insert z r) []) : hierarchy n m t s [] := by
  let f w := if w=a ∨ w=b then z else w
  apply transport (prev := []) (extra := []) f _ h
  intro y hy d p q _ o
  rcases Finset.mem_insert.mp hy with rfl | old
  · exact binDir hz d (o a (hs ▸ Finset.mem_union_left _ (by simp)) (by simp [f]))
      (o b (hs ▸ Finset.mem_union_left _ (by simp)) (by simp [f]))
  · have x : y ≠ a := fun e => na (e ▸ old)
    have x' : y ≠ b := fun e => nb (e ▸ old)
    exact o y (hs ▸ Finset.mem_union_right _ old) (by simp [f,x,x'])

private theorem one {m t n : Nat} {s r : Finset Nat} {a b z : Nat}
    (ha : a ∈ s) (hb : b ∈ s) (sub : r ⊆ s) (diff : b ≠ a) (db : b ∉ r)
    (merge : ∀ d p q, oriented d a p q → oriented d b p q → oriented d z p q)
    (h : hierarchy n m t (insert z r) []) : hierarchy (n+1) m t s [] := by
  apply remember ha
  let f (x : Nat) := if x=b then z else x
  apply transport (prev := []) (extra := [a]) f _ h
  intro y hy d p q seen o
  rcases Finset.mem_insert.mp hy with rfl | old
  · apply merge d p q (seen a (by simp))
    exact o b (Finset.mem_erase.mpr ⟨diff,hb⟩) (by simp [f])
  · by_cases eq : y = a
    · exact eq ▸ seen a (by simp)
    · have ne : y ≠ b := fun e => db (e ▸ old)
      exact o y (Finset.mem_erase.mpr ⟨eq,sub old⟩) (by simp [f,ne])

private theorem two {m t n s r a b z} (hs : s = {a,b} ∪ r) (hz : z ∈ a9 m a b) (diff : a ≠ b)
    (h : hierarchy n m t (insert z r) []) : hierarchy (n+2) m t s [] := by
  have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  apply remember ha
  apply remember (Finset.mem_erase.mpr ⟨diff.symm,hb⟩)
  apply transport (prev := []) (extra := [b,a]) id _ h
  intro y hy d p q seen o
  rcases Finset.mem_insert.mp hy with rfl | old
  · exact binDir hz d (seen a (by simp)) (seen b (by simp))
  · by_cases e : y=a
    · exact e ▸ seen a (by simp)
    by_cases e' : y=b
    · exact e' ▸ seen b (by simp)
    · exact o y (Finset.mem_erase.mpr ⟨e',Finset.mem_erase.mpr ⟨e,hs ▸ Finset.mem_union_right _ old⟩⟩) rfl

private theorem unary {m t a z s r zs} (hs : s = {a} ∪ r) (hz : z ∈ d1 m a)
    (tail : e1 (a9 m) (d1 m) t false zs (insert z r)) : HasSharedSignal m t s := by
  have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  refine ⟨fun x => decide (x=a),fun _ => true,a,fun _ _ _ _ ord => ord a ha (by simp),?_⟩
  intro p q hp hq same o bad
  obtain ⟨w,hw,drop⟩ := E8 (fun x : Nat => x.testBit p = true ∧ x.testBit q = false)
    bad (t6 m p q) (by simp) (Bl tail)
  rcases Finset.mem_insert.mp hw with rfl | old
  · obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
    simp [Nat.testBit_xor,hp,hq,same] at drop
  · by_cases e : w=a
    · subst w
      simp [same] at drop
    · exact o w (hs ▸ Finset.mem_union_right _ old) (by simp [e]) drop

/-- For a one-negation trace on any finite Boolean sample domain, each gate
above the unate budget can introduce one additional increasing shared signal. -/
theorem traceHierarchy {m t : Nat} : ∀ {zs s nb} (n : Nat), e1 (a9 m) (d1 m) t nb zs s →
    zs.length ≤ s.card+n → hierarchy n m t s [] := by
  intro zs
  induction zs with
  | nil =>
    intro s nb n path _
    exact ofUnate _ _ (traceUnate path (by simp))
  | cons z zs ih =>
    intro s nb n path limit
    cases n with
    | zero => exact ofUnate _ _ (traceUnate path (by omega))
    | succ n =>
      cases n with
      | zero => exact ofSingle (traceHasSharedSignal path limit)
      | succ n =>
        simp only [List.length_cons] at limit
        rcases path with ⟨_, ⟨_, r, ⟨a,b,hab,rfl,hz⟩, fresh, hs,rfl⟩, tail⟩ |
            ⟨_, _, ⟨_, r, ⟨a,rfl,hz⟩, _, hs,rfl⟩, tail⟩
        · have count := budget hab hs fresh
          have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
          have sub : r ⊆ s := hs ▸ Finset.subset_union_right
          by_cases ka : a ∈ r <;> by_cases kb : b ∈ r
          · have twoKept := Finset.one_lt_card.mpr
              ⟨a,Finset.mem_inter.mpr (show a ∈ ({a,b} : Finset Nat) ∧ a ∈ r from ⟨by simp,ka⟩),
               b,Finset.mem_inter.mpr ⟨by simp,kb⟩,hab⟩
            exact two hs hz hab (ih n tail (by omega))
          · have pos := Finset.card_pos.mpr ⟨a,Finset.mem_inter.mpr
              (show a ∈ ({a,b} : Finset Nat) ∧ a ∈ r from ⟨by simp,ka⟩)⟩
            exact one ha hb sub hab.symm kb (fun d _ _ => binDir hz d) (ih (n+1) tail (by omega))
          · have pos := Finset.card_pos.mpr ⟨b,Finset.mem_inter.mpr
              (show b ∈ ({a,b} : Finset Nat) ∧ b ∈ r from ⟨by simp,kb⟩)⟩
            exact one hb ha sub hab ka (fun d _ _ x y => binDir hz d y x) (ih (n+1) tail (by omega))
          · exact neither hs hz ka kb (ih (n+2) tail (by omega))
        · exact extend (ofSingle (unary hs hz tail)) (by omega)

#print axioms traceHierarchy
end PEqualNP.Outside.V_meta_125004_aux.SharedSignal
