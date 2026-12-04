import RootEngine

namespace PEqualNP.Outside.V_meta_125004_aux.SharedSignal

/-- The wire has no downward transition between these samples. -/
def rises (w p q : Nat) : Prop :=
  ¬ (w.testBit p = true ∧ w.testBit q = false)

def oriented (d : Bool) (w p q : Nat) : Prop :=
  if d then rises w p q else rises w q p

def MonotoneOn (m t : Nat) (s : Finset Nat) : Prop :=
  ∀ p q, m.testBit p = true → m.testBit q = true →
    (∀ w ∈ s, rises w p q) → rises t p q

def UnateOn (m t : Nat) (s : Finset Nat) : Prop :=
  ∃ sign : Nat → Bool, ∀ p q, m.testBit p = true → m.testBit q = true →
    (∀ w ∈ s, oriented (sign w) w p q) → rises t p q

/-- One monotone signal summarizes the shared group.  On either fiber of
that signal, the remaining wires have a common choice of unate signs. -/
def HasSharedSignal (m t : Nat) (s : Finset Nat) : Prop :=
  ∃ (group sign : Nat → Bool) (u : Nat),
    (∀ p q, m.testBit p = true → m.testBit q = true →
      (∀ w ∈ s, group w = true → rises w p q) → rises u p q) ∧
    (∀ p q, m.testBit p = true → m.testBit q = true → u.testBit p = u.testBit q →
      (∀ w ∈ s, group w = false → oriented (sign w) w p q) → rises t p q)

private theorem constantDirection {a p q} (eq : a.testBit p = a.testBit q) (d : Bool) :
    oriented d a p q := by
  cases d <;> simp [oriented, rises, eq]

private theorem combineUp {m a b z p q : Nat} (hz : z ∈ a9 m a b)
    (ha : rises a p q) (hb : rises b p q) : rises z p q :=
  fun bad => (t6 m p q a b z hz bad).elim ha hb

private theorem combine {m a b z p q : Nat} (hz : z ∈ a9 m a b) (d : Bool)
    (ha : oriented d a p q) (hb : oriented d b p q) : oriented d z p q := by
  cases d <;> exact combineUp hz ha hb

private theorem invert {m a z p q : Nat} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (hz : z ∈ d1 m a) (h : oriented false a p q) : rises z p q := by
  obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
  simpa [rises, oriented, Nat.testBit_xor, hp, hq, and_comm] using h

private theorem binaryBudget {s r : Finset Nat} {a b z} (hab : a ≠ b)
    (hs : s = {a,b} ∪ r) (fresh : z ∉ s) :
    (insert z r).card + 1 = s.card + (({a,b} : Finset Nat) ∩ r).card := by
  have hz : z ∉ r := fun h => fresh (hs ▸ Finset.mem_union_right _ h)
  rw [Finset.card_insert_of_notMem hz, hs]
  have h := Finset.card_union_add_card_inter ({a,b} : Finset Nat) r
  rw [Finset.card_pair hab] at h
  omega

private theorem unaryBudget {s r : Finset Nat} {a z} (hs : s = {a} ∪ r) (fresh : z ∉ s) :
    (insert z r).card = s.card + (({a} : Finset Nat) ∩ r).card := by
  have hz : z ∉ r := fun h => fresh (hs ▸ Finset.mem_union_right _ h)
  rw [Finset.card_insert_of_notMem hz, hs]
  have h := Finset.card_union_add_card_inter ({a} : Finset Nat) r
  rw [Finset.card_singleton] at h
  omega

private theorem ofTight {m t zs s nb} (tail : e1 (a9 m) (d1 m) t nb zs s)
    (budget : zs.length < s.card) : MonotoneOn m t s := by
  intro p q _ _ ordered bad
  have h := h8 tail
  have lim := l3 h
  obtain ⟨v, hv, falls⟩ := B4 (fun x : Nat => x.testBit p = true ∧ x.testBit q = false)
    bad (t6 m p q) h (by omega)
  exact ordered v hv falls

private theorem ofPositive {m t zs s} (tail : e1 (a9 m) (d1 m) t false zs s) :
    MonotoneOn m t s := by
  intro p q _ _ ordered bad
  obtain ⟨v, hv, falls⟩ := E8 (fun x : Nat => x.testBit p = true ∧ x.testBit q = false)
    bad (t6 m p q) (by simp) (Bl tail)
  exact ordered v hv falls

private theorem monoUnate {m t s} (h : MonotoneOn m t s) : UnateOn m t s :=
  ⟨fun _ => true, h⟩

private theorem unateShared {m t s} (h : UnateOn m t s) : HasSharedSignal m t s := by
  obtain ⟨sign, use⟩ := h
  refine ⟨fun _ => false, sign, 0, ?_, ?_⟩
  · simp [rises]
  · intro p q hp hq _ o
    exact use p q hp hq (fun w hw => o w hw rfl)

private theorem monoBin {m t s r a b z} (hs : s = {a,b} ∪ r) (hz : z ∈ a9 m a b)
    (h : MonotoneOn m t (insert z r)) : MonotoneOn m t s := by
  intro p q hp hq o
  apply h p q hp hq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | old
  · exact combineUp hz (o a (hs ▸ Finset.mem_union_left _ (by simp)))
      (o b (hs ▸ Finset.mem_union_left _ (by simp)))
  · exact o w (hs ▸ Finset.mem_union_right _ old)

private def pull (f : Nat → Bool) (a b z w : Nat) : Bool :=
  if w = a ∨ w = b then f z else f w

private theorem unateBin {m t s r a b z} (hs : s = {a,b} ∪ r) (hz : z ∈ a9 m a b)
    (da : a ∉ r) (db : b ∉ r) (h : UnateOn m t (insert z r)) : UnateOn m t s := by
  obtain ⟨sign,use⟩ := h
  refine ⟨pull sign a b z, ?_⟩
  intro p q hp hq o
  apply use p q hp hq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | old
  · apply combine hz
    · simpa [pull] using o a (hs ▸ Finset.mem_union_left _ (by simp))
    · simpa [pull] using o b (hs ▸ Finset.mem_union_left _ (by simp))
  · have na : w ≠ a := fun e => da (e ▸ old)
    have nb : w ≠ b := fun e => db (e ▸ old)
    simpa [pull,na,nb] using o w (hs ▸ Finset.mem_union_right _ old)

private theorem unateInv {m t s r a z} (hs : s = {a} ∪ r) (hz : z ∈ d1 m a)
    (da : a ∉ r) (h : MonotoneOn m t (insert z r)) : UnateOn m t s := by
  refine ⟨fun w => decide (w ≠ a), ?_⟩
  intro p q hp hq o
  apply h p q hp hq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | old
  · apply invert hp hq hz
    simpa using o a (hs ▸ Finset.mem_union_left _ (by simp))
  · have ne : w ≠ a := fun e => da (e ▸ old)
    simpa [ne,oriented] using o w (hs ▸ Finset.mem_union_right _ old)

/-- One gate of slack above a binary tree allows a unate output on the domain. -/
theorem traceUnate {m t : Nat} : ∀ {zs s nb}, e1 (a9 m) (d1 m) t nb zs s →
    zs.length ≤ s.card → UnateOn m t s := by
  intro zs
  induction zs with
  | nil =>
    intro s nb path _
    change s = {t} at path
    exact monoUnate (fun _ _ _ _ o => o t (by simp [path]))
  | cons z zs ih =>
    intro s nb path limit
    simp only [List.length_cons] at limit
    rcases path with ⟨_, ⟨_, r, ⟨a,b,hab,rfl,hz⟩, fresh, hs,rfl⟩, tail⟩ |
        ⟨_, _, ⟨_, r, ⟨a,rfl,hz⟩, fresh, hs,rfl⟩, tail⟩
    · have card := binaryBudget hab hs fresh
      by_cases keep : ∃ v, v ∈ ({a,b} : Finset Nat) ∧ v ∈ r
      · obtain ⟨v, hv, hr⟩ := keep
        have pos := Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hv,hr⟩⟩
        exact monoUnate (monoBin hs hz (ofTight tail (by omega)))
      · apply unateBin hs hz (fun h => keep ⟨a, by simp, h⟩) (fun h => keep ⟨b, by simp, h⟩)
        exact ih tail (by omega)
    · have card := unaryBudget hs fresh
      have lower := l3 (h8 tail)
      apply unateInv hs hz _ (ofPositive tail)
      intro kept
      have pos := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
        (show a ∈ ({a} : Finset Nat) ∧ a ∈ r from ⟨by simp,kept⟩)⟩
      omega

private theorem groupBin {m t s r a b z} (hs : s = {a,b} ∪ r) (hz : z ∈ a9 m a b)
    (da : a ∉ r) (db : b ∉ r) (h : HasSharedSignal m t (insert z r)) :
    HasSharedSignal m t s := by
  obtain ⟨g,d,u,source,use⟩ := h
  have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  have hb : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  have sub : r ⊆ s := hs ▸ Finset.subset_union_right
  refine ⟨pull g a b z, pull d a b z, u, ?_, ?_⟩
  · intro p q hp hq o
    apply source p q hp hq
    intro w hw hgroup
    rcases Finset.mem_insert.mp hw with rfl | old
    · exact combineUp hz (o a ha (by simpa [pull] using hgroup))
        (o b hb (by simpa [pull] using hgroup))
    · have na : w ≠ a := fun e => da (e ▸ old)
      have nb : w ≠ b := fun e => db (e ▸ old)
      exact o w (sub old) (by simpa [pull,na,nb] using hgroup)
  · intro p q hp hq same o
    apply use p q hp hq same
    intro w hw hgroup
    rcases Finset.mem_insert.mp hw with rfl | old
    · apply combine hz
      · simpa [pull] using o a ha (by simpa [pull] using hgroup)
      · simpa [pull] using o b hb (by simpa [pull] using hgroup)
    · have na : w ≠ a := fun e => da (e ▸ old)
      have nb : w ≠ b := fun e => db (e ▸ old)
      simpa [pull,na,nb] using o w (sub old) (by simpa [pull,na,nb] using hgroup)

private theorem groupRetained {m t : Nat} {s r : Finset Nat} {a b z : Nat}
    (ha : a ∈ s) (hb : b ∈ s) (sub : r ⊆ s) (diff : b ≠ a) (db : b ∉ r)
    (merge : ∀ d p q, oriented d a p q → oriented d b p q → oriented d z p q)
    (h : UnateOn m t (insert z r)) : HasSharedSignal m t s := by
  obtain ⟨d,use⟩ := h
  refine ⟨fun w => decide (w = a), fun w => if w = b then d z else d w, a, ?_, ?_⟩
  · intro p q _ _ o
    exact o a ha (by simp)
  · intro p q hp hq same o
    apply use p q hp hq
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | old
    · apply merge
      · exact constantDirection same _
      · simpa using o b hb (by simp [diff])
    · by_cases eq : w = a
      · subst w
        exact constantDirection same _
      · have ne : w ≠ b := fun e => db (e ▸ old)
        simpa [ne] using o w (sub old) (by simp [eq])

private theorem groupInv {m t s r a z} (hs : s = {a} ∪ r) (hz : z ∈ d1 m a)
    (h : MonotoneOn m t (insert z r)) : HasSharedSignal m t s := by
  have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
  refine ⟨fun w => decide (w = a), fun _ => true, a, ?_, ?_⟩
  · intro p q _ _ o
    exact o a ha (by simp)
  · intro p q hp hq same o
    apply h p q hp hq
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | old
    · exact invert hp hq hz (constantDirection same false)
    · by_cases eq : w = a
      · subst w
        exact constantDirection same true
      · exact o w (hs ▸ Finset.mem_union_right _ old) (by simp [eq])

/-- With two gates of slack and one allowed negation there is a single
shared monotone signal.  The same group and signs work for all sample pairs. -/
theorem traceHasSharedSignal {m t : Nat} : ∀ {zs s nb}, e1 (a9 m) (d1 m) t nb zs s →
    zs.length ≤ s.card + 1 → HasSharedSignal m t s := by
  intro zs
  induction zs with
  | nil =>
    intro s nb path _
    change s = {t} at path
    exact unateShared (monoUnate (fun _ _ _ _ o => o t (by simp [path])))
  | cons z zs ih =>
    intro s nb path limit
    simp only [List.length_cons] at limit
    rcases path with ⟨_, ⟨_, r, ⟨a,b,hab,rfl,hz⟩, fresh, hs,rfl⟩, tail⟩ |
        ⟨_, _, ⟨_, r, ⟨a,rfl,hz⟩, fresh, hs,rfl⟩, tail⟩
    · have card := binaryBudget hab hs fresh
      have ha : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have sub : r ⊆ s := hs ▸ Finset.subset_union_right
      by_cases ka : a ∈ r <;> by_cases kb : b ∈ r
      · have two := Finset.one_lt_card.mpr
          ⟨a, Finset.mem_inter.mpr (show a ∈ ({a,b} : Finset Nat) ∧ a ∈ r from ⟨by simp,ka⟩),
           b, Finset.mem_inter.mpr ⟨by simp,kb⟩, hab⟩
        exact unateShared (monoUnate (monoBin hs hz (ofTight tail (by omega))))
      · have pos := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
          (show a ∈ ({a,b} : Finset Nat) ∧ a ∈ r from ⟨by simp,ka⟩)⟩
        exact groupRetained ha hb sub hab.symm kb (fun d _ _ => combine hz d)
          (traceUnate tail (by omega))
      · have pos := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr
          (show b ∈ ({a,b} : Finset Nat) ∧ b ∈ r from ⟨by simp,kb⟩)⟩
        exact groupRetained hb ha sub hab ka (fun d _ _ h₁ h₂ => combine hz d h₂ h₁)
          (traceUnate tail (by omega))
      · exact groupBin hs hz ka kb (ih tail (by omega))
    · exact groupInv hs hz (ofPositive tail)

#print axioms traceUnate
#print axioms traceHasSharedSignal
end PEqualNP.Outside.V_meta_125004_aux.SharedSignal
