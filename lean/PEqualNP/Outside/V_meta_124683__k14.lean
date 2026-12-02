import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sublists
import Mathlib.Tactic
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124683__k14.Foudress

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmPostCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) false
              (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
               st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
               st (Nat.lor x y) fun zc =>
               st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
                 Bool.rec (motive := fun _ => Bool) false
                   (Bool.rec (motive := fun _ => Bool)
                     (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
                      st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
                      st (Nat.xor zlo zhi) fun zs1 =>
                      st (Nat.land zlo zs1) fun zs0 =>
                      st (Nat.lor pmPostCut (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
                         let withRest := fun f => revK mid post fun m => revK pre m f
                         let z : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
                         orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (Bool.rec (motive := fun _ => Bool) false
                               (withRest fun r => callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (z :: r))
                               (Nat.beq baseZ m60))
                             (Nat.ble (Nat.sub sz 1) maxNext))
                         (orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub pz0 a.c) fun pza =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (Bool.rec (motive := fun _ => Bool) false
                                   (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (z :: a :: r))
                                   (Nat.beq (Nat.lor baseZ sa) m60))
                                 (Nat.beq (Nat.land pza guard) guard))
                             (Nat.ble sz maxNext))
                         (orB
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub pz0 b.c) fun pzb =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (Bool.rec (motive := fun _ => Bool) false
                                   (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (z :: b :: r))
                                   (Nat.beq (Nat.lor baseZ sb) m60))
                                 (Nat.beq (Nat.land pzb guard) guard))
                             (Nat.ble sz maxNext))
                           (Bool.rec (motive := fun _ => Bool) false
                             (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                               Bool.rec (motive := fun _ => Bool) false
                                 (withRest fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (z :: a :: b :: r))
                                 (Nat.beq (Nat.land pzab guard) guard))
                             (Nat.ble (Nat.succ sz) maxNext)))))
                     false (memW tt ws))
                   (Nat.beq (Nat.land pz0 guard) guard))
              (porOk ls a.tt b.tt tt))
            false (Nat.beq tt b.tt))
          false (Nat.beq tt a.tt))
        false (Nat.beq tt cell))
      false (Nat.beq tt 0)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
      st (Nat.lor pmCut (ncuts d post)) fun pmPostCut =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (prePostCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (let zs0 := Nat.land a.hi a.s1
             let z : W := ⟨tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, zs0, a.s1, a.b, a.a, a.c⟩
             orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (revK pre post fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (z :: r))
                      (Nat.beq (Nat.lor prePostCut (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (revK pre post fun r => callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (z :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              Bool.rec (motive := fun _ => Bool)
                (st (Nat.sub nu 1) fun nu1 =>
                  stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih nu1) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if Nat.beq tt 0 || Nat.beq tt cell || Nat.beq tt a.tt || Nat.beq tt b.tt then [] else
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if memW tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb (Nat.lor pmCut (ncuts d post)) pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases Nat.beq (Nat.land a.tt b.tt) 0 <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) cell <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) a.tt <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.land a.tt b.tt) b.tt <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases memW (Nat.land a.tt b.tt) ws
        · simp only [↓reduceIte, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
        · simp
  · cases Nat.beq (Nat.lor a.tt b.tt) 0 <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) cell <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) a.tt <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases Nat.beq (Nat.lor a.tt b.tt) b.tt <;> simp only [↓reduceIte, Bool.false_eq_true, List.any_nil]
    cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases memW (Nat.lor a.tt b.tt) ws
        · simp only [↓reduceIte, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
        · simp

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      st (Nat.lor pmCut (ncuts d post)) (fun pmPostCut =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmPostCut pre mid post false))) = _
    rw [st_eq, st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (st (Nat.sub nu 1) fun nu1 =>
        stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) nu1) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true', st_eq]
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (st (Nat.sub nu 1) fun nu1 =>
        stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) nu1) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

def selectWires : List W → ℕ → List W
  | [], _ => []
  | w :: ws, bits =>
    let tail := selectWires ws (bits >>> 1)
    if bits.testBit 0 then w :: tail else tail

def rootsFromMasks (inpw : List W) (binit : ℕ) (masks : List ℕ) : List St :=
  masks.map fun bits =>
    let ws := selectWires inpw bits
    ⟨0, Nat.sub binit (sumC ws), ws⟩

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          have hne_pre : (Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) 0 ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) M ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) a.tt ||
              Nat.beq (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) b.tt) = false := by
            have hza : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
            have hzb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
            have hzf : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by cases isOr <;> simp [hz_eq]
            rw [hzf]
            have h0 : Nat.beq z 0 = false := by cases h : Nat.beq z 0; rfl; exact absurd (Nat.beq_eq.mp h) hz_props.2.1
            have h1 : Nat.beq z M = false := by cases h : Nat.beq z M; rfl; exact absurd (Nat.beq_eq.mp h) hz_props.2.2
            have h2 : Nat.beq z a.tt = false := by cases h : Nat.beq z a.tt; rfl; exact absurd (Nat.beq_eq.mp h) hza
            have h3 : Nat.beq z b.tt = false := by cases h : Nat.beq z b.tt; rfl; exact absurd (Nat.beq_eq.mp h) hzb
            simp [h0, h1, h2, h3]
          have hmem_f : memW (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = false := by
            have hzf : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by cases isOr <;> simp [hz_eq]
            rw [hzf, memW_eq]
            cases hm : (ws.map W.tt).contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp hm)) hout
          simp only [hne_pre, hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmem_f]
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive := fun _ => Bool)
          (st (Nat.sub nu 1) fun nu1 =>
            stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
              (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
              (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu1) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          rw [st_eq]
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 1567445865

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def prependChoices {α : Type} (a : α) : List (List α) → List (List α)
  | [] => []
  | l :: ls => l :: (a :: l) :: prependChoices a ls

lemma prependChoices_eq {α : Type} (a : α) (ls : List (List α)) :
    prependChoices a ls = ls.flatMap (fun l => [l, a :: l]) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [prependChoices, List.flatMap_cons, List.cons_append, List.nil_append, ih]

def enumerateSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: ls => prependChoices a (enumerateSublists ls)

lemma enumerateSublists_eq {α : Type} (ls : List α) : enumerateSublists ls = ls.sublists := by
  induction ls with
  | nil => rfl
  | cons a ls ih => rw [enumerateSublists, prependChoices_eq, ih, List.sublists_cons, List.bind_eq_flatMap]

theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : (((enumerateSublists inpw).filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ enumerateSublists inpw := by
    rw [enumerateSublists_eq]
    exact List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ (enumerateSublists inpw).filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
namespace DiagonalRestriction

def incidenceMatrix (K : Type*) [Zero K] [One K] {α β : Type*}
    (A : α → β → Bool) : Matrix α β K :=
  fun x y => if A x y then 1 else 0

theorem rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {q : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) :
    q ≤ (incidenceMatrix K A).rank := by
  classical
  have minor : (incidenceMatrix K A).submatrix row col = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.submatrix, incidenceMatrix, Matrix.one_apply, diag, h]
  have h := (incidenceMatrix K A).rank_submatrix_le row col
  simpa only [minor, Matrix.rank_one, Fintype.card_fin] using h

theorem distance_mul_log_rank_lower_bound (K X : Type*) [Field K] [PseudoMetricSpace X]
    {α β : Type*} [Fintype β] {q : ℕ} (hq : 0 < q)
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (x y : X) :
    dist x y * Real.logb 2 (q : ℝ) ≤
      dist x y * Real.logb 2 ((incidenceMatrix K A).rank : ℝ) := by
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast hq
  · exact_mod_cast rank_lower_bound K A row col diag

theorem rectangle_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (left : Fin k → Set α) (right : Fin k → Set β)
    (cover : ∀ x y, A x y = true ↔ ∃ t, x ∈ left t ∧ y ∈ right t) : q ≤ k := by
  classical
  have hit (i : Fin q) : ∃ t, row i ∈ left t ∧ col i ∈ right t :=
    (cover _ _).mp (by simp [diag])
  choose label member using hit
  have injective : Function.Injective label := by
    intro i j same
    have crossed : A (row i) (col j) = true :=
      (cover _ _).mpr ⟨label i, (member i).1, same ▸ (member j).2⟩
    simpa only [diag, decide_eq_true_eq] using crossed
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label injective

theorem cut_alphabet_lower_bound (K : Type*) [Field K] {α β σ : Type*}
    [Fintype β] [Fintype σ] {q : ℕ} (A : α → β → Bool)
    (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (L : Matrix α σ K) (R : Matrix σ β K) (factors : incidenceMatrix K A = L * R) :
    q ≤ Fintype.card σ := by
  calc
    q ≤ (incidenceMatrix K A).rank := rank_lower_bound K A row col diag
    _ = (L * R).rank := congrArg Matrix.rank factors
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card σ := Matrix.rank_le_card_width L

theorem binary_cut_capacity (K : Type*) [Field K] {α β : Type*}
    [Fintype β] {q h : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j))
    (L : Matrix α (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) β K)
    (factors : incidenceMatrix K A = L * R) : q ≤ 2 ^ h := by
  simpa only [Fintype.card_fin] using
    cut_alphabet_lower_bound K A row col diag L R factors

def table (x y : Fin 6) : Bool := TARGET_FULL.testBit (6 * x.val + y.val)

def row : Fin 3 → Fin 6 := ![0, 1, 3]

def col : Fin 3 → Fin 6 := ![5, 2, 1]

lemma diagonal : ∀ i j, table (row i) (col j) = decide (i = j) := by decide +kernel

lemma table_log_rank (K X : Type*) [Field K] [PseudoMetricSpace X] (x y : X) :
    dist x y * Real.logb 2 3 ≤ dist x y * Real.logb 2 ((incidenceMatrix K table).rank : ℝ) :=
  distance_mul_log_rank_lower_bound K X (by decide) table row col diagonal x y

lemma table_cover {k : ℕ} (left right : Fin k → Set (Fin 6))
    (cover : ∀ x y, table x y = true ↔ ∃ t, x ∈ left t ∧ y ∈ right t) : 3 ≤ k :=
  rectangle_cover_lower_bound table row col diagonal left right cover

lemma binary_cut_needs_two_bits (K : Type*) [Field K] {h : ℕ}
    (L : Matrix (Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin 6) K)
    (factors : incidenceMatrix K table = L * R) : 2 ≤ h := by
  have bound := binary_cut_capacity K table row col diagonal L R factors
  by_contra small
  have cases : h = 0 ∨ h = 1 := by omega
  rcases cases with rfl | rfl <;> norm_num at bound

def tensorPowerTable {α β : Type*} (A : α → β → Bool) (t : ℕ)
    (x : Fin t → α) (y : Fin t → β) : Bool :=
  decide (∀ s, A (x s) (y s) = true)

theorem tensorPower_diagonal {α β : Type*} {q : ℕ} (A : α → β → Bool)
    (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) :
    ∃ (rows : Fin (q ^ t) → (Fin t → α)) (cols : Fin (q ^ t) → (Fin t → β)),
      ∀ i j, tensorPowerTable A t (rows i) (cols j) = decide (i = j) := by
  classical
  let labels : (Fin t → Fin q) ≃ Fin (q ^ t) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i s => row (labels.symm i s), fun i s => col (labels.symm i s), ?_⟩
  intro i j
  by_cases eq : i = j
  · subst j
    simp [tensorPowerTable, diag]
  · have differ : ¬ ∀ s, labels.symm i s = labels.symm j s :=
      fun pointwise => eq (labels.symm.injective (funext pointwise))
    simp [tensorPowerTable, diag, differ, eq]

theorem tensorPower_rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β]
    {q : ℕ} (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) :
    q ^ t ≤ (incidenceMatrix K (tensorPowerTable A t)).rank := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  exact rank_lower_bound K (tensorPowerTable A t) rows cols diagonal

theorem tensorPower_distance_mul_log_rank_lower_bound (K X : Type*) [Field K] [PseudoMetricSpace X]
    {α β : Type*} [Fintype β] {q : ℕ} (hq : 0 < q)
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ) (x y : X) :
    dist x y * ((t : ℝ) * Real.logb 2 (q : ℝ)) ≤
      dist x y * Real.logb 2 ((incidenceMatrix K (tensorPowerTable A t)).rank : ℝ) := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  have bound := distance_mul_log_rank_lower_bound K X (pow_pos hq t)
    (tensorPowerTable A t) rows cols diagonal x y
  simpa only [Nat.cast_pow, Real.logb_pow] using bound

theorem tensorPower_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (diag : ∀ i j, A (row i) (col j) = decide (i = j)) (t : ℕ)
    (left : Fin k → Set (Fin t → α)) (right : Fin k → Set (Fin t → β))
    (cover : ∀ x y, tensorPowerTable A t x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    q ^ t ≤ k := by
  obtain ⟨rows, cols, diagonal⟩ := tensorPower_diagonal A row col diag t
  exact rectangle_cover_lower_bound (tensorPowerTable A t) rows cols diagonal left right cover

theorem twoCopy_rectangle_cover {k : ℕ} (left right : Fin k → Set (Fin 2 → Fin 6))
    (cover : ∀ x y, tensorPowerTable table 2 x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    9 ≤ k := by
  exact tensorPower_cover_lower_bound table row col diagonal 2 left right cover

theorem twoCopy_cut_needs_four_bits (K : Type*) [Field K] {h : ℕ}
    (L : Matrix (Fin 2 → Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin 2 → Fin 6) K)
    (factors : incidenceMatrix K (tensorPowerTable table 2) = L * R) : 4 ≤ h := by
  obtain ⟨rows, cols, diag⟩ := tensorPower_diagonal table row col diagonal 2
  have bound : 9 ≤ 2 ^ h :=
    binary_cut_capacity K (tensorPowerTable table 2) rows cols diag L R factors
  by_contra small
  have atMost : h ≤ 3 := by omega
  have power : (2 : ℕ) ^ h ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) atMost
  norm_num at power
  omega

end DiagonalRestriction

lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by
  constructor
  · intro zero
    have mat : DiagonalRestriction.incidenceMatrix ℚ DiagonalRestriction.table = 0 := by
      ext x y
      simp [DiagonalRestriction.incidenceMatrix, DiagonalRestriction.table, zero]
    have lower := DiagonalRestriction.table_log_rank ℚ ℝ 0 1
    rw [mat, Matrix.rank_zero] at lower
    have positive : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
    apply (not_le_of_gt positive)
    simpa [Real.dist_eq] using lower
  constructor
  · intro full
    have h (x y : Fin 6) : DiagonalRestriction.table x y = true := by
      have bound : 6 * x.val + y.val < NM := by unfold NM; omega
      simpa only [DiagonalRestriction.table, full, testBit_CELL, decide_eq_true_eq] using bound
    have lower := DiagonalRestriction.table_cover (k := 1) (fun _ => Set.univ) (fun _ => Set.univ) (by
      intro x y
      simp [h])
    omega
  · decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (1567445865 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def PieceProofs {α : Type} (states : List α) (test : α → Bool) : List ℕ → ℕ → Prop
  | [], start => (states.drop start).all test = true
  | n :: more, start => ((states.drop start).take n).all test = true ∧
      PieceProofs states test more (start + n)

theorem all_of_pieces {α : Type} (states : List α) (test : α → Bool) (lengths : List ℕ)
    (pieces : PieceProofs states test lengths 0) : states.all test = true := by
  have fromIndex (ls : List ℕ) (start : ℕ) (h : PieceProofs states test ls start) :
      (states.drop start).all test = true := by
    induction ls generalizing start with
    | nil => exact h
    | cons n more ih => exact all_next states test start n h.1 (ih (start + n) h.2)
  exact fromIndex lengths 0 pieces

theorem split_one_not {cell target ngoal m60 guard k : ℕ} {roots : List St}
    (binary unary : List ℕ)
    (miss : roots.all (fun s => !isGoalW target s.ws) = true)
    (b : PieceProofs (roots.flatMap (kidsLB cell m60 guard (k + 2)))
      (fun s => !noptF cell target ngoal m60 guard (k + 2) 1 s.ls s.pz s.ws) binary 0)
    (u : PieceProofs (roots.flatMap (kidsLU cell m60 guard (k + 2)))
      (fun s => !noptF cell target ngoal m60 guard (k + 2) 0 s.ls s.pz s.ws) unary 0) :
    roots.all (fun s => !noptF cell target ngoal m60 guard (k + 3) 1 s.ls s.pz s.ws) = true :=
  expand_refute cell target ngoal m60 guard k 1 roots miss
    (all_of_pieces _ _ binary b) (all_of_pieces _ _ unary u)

def packedInput (tt lo hi a b : ℕ) : W :=
  ⟨tt, lo, hi, lo &&& (lo ^^^ hi), lo ^^^ hi, a, b, a ||| b⟩

def swapCells (p q w : ℕ) : ℕ :=
  if w.testBit p = w.testBit q then w else (w ^^^ (2 ^ p)) ^^^ (2 ^ q)

lemma testBit_swapCells (p q w i : ℕ) :
    (swapCells p q w).testBit i = w.testBit (Equiv.swap p q i) := by
  by_cases hp : i = p <;> by_cases hq : i = q
  · subst p; subst q; simp [swapCells]
  · subst i
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hq]
  · subst i
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit p = w.testBit q
    · simp [swapCells, h]
    · cases a : w.testBit p <;> cases b : w.testBit q <;>
        simp_all [swapCells, Nat.testBit_xor, Ne.symm hp]
  · rw [Equiv.swap_apply_of_ne_of_ne hp hq]
    by_cases h : w.testBit p = w.testBit q <;>
      simp [swapCells, h, Nat.testBit_xor, Ne.symm hp, Ne.symm hq]

lemma swapCells_involutive (p q : ℕ) : Function.Involutive (swapCells p q) := by
  intro w
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_swapCells, Equiv.swap_apply_self]

def reindexCells : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (p,q) :: rest, w => reindexCells rest (swapCells p q w)

lemma reindexCells_injective (π : List (ℕ × ℕ)) : Function.Injective (reindexCells π) := by
  induction π with
  | nil => exact fun _ _ h => h
  | cons pq rest ih =>
    exact ih.comp (swapCells_involutive pq.1 pq.2).injective

lemma reindexCells_zero (π : List (ℕ × ℕ)) : reindexCells π 0 = 0 := by
  induction π with
  | nil => rfl
  | cons pq rest ih => simpa [reindexCells, swapCells] using ih

lemma reindexCells_and (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x &&& y) = reindexCells π x &&& reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x &&& y) = swapCells pq.1 pq.2 x &&& swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_or (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ||| y) = reindexCells π x ||| reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ||| y) = swapCells pq.1 pq.2 x ||| swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma reindexCells_xor (π : List (ℕ × ℕ)) (x y : ℕ) :
    reindexCells π (x ^^^ y) = reindexCells π x ^^^ reindexCells π y := by
  induction π generalizing x y with
  | nil => rfl
  | cons pq rest ih =>
    have h : swapCells pq.1 pq.2 (x ^^^ y) = swapCells pq.1 pq.2 x ^^^ swapCells pq.1 pq.2 y := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp [testBit_swapCells]
    simp only [reindexCells, h, ih]

lemma build_reindex {M goal k nu : ℕ} {av : Finset ℕ}
    (h : build (bopM M) (uopM M) goal k nu av) (π : List (ℕ × ℕ)) :
    build (bopM (reindexCells π M)) (uopM (reindexCells π M)) (reindexCells π goal)
      k nu (av.image (reindexCells π)) := by
  have inj := reindexCells_injective π
  induction k generalizing av nu with
  | zero => exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, ab, z, hz, tail⟩ | ⟨n, hn, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inl ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
        fun he => ab (inj he), _, ?_, htail⟩)
      simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1.elim (fun e => Or.inl (e ▸ reindexCells_and π a b))
        (fun e => Or.inr (e ▸ reindexCells_or π a b)), ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))
    · have htail := ih tail
      rw [Finset.image_insert] at htail
      refine Or.inr (Or.inr ⟨n, hn, _, Finset.mem_image_of_mem _ ha, _, ?_, htail⟩)
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
      refine ⟨hz.1 ▸ reindexCells_xor π M a, ?_, fun e => hz.2.2 (inj e)⟩
      exact fun e => hz.2.1 (inj (e.trans (reindexCells_zero π).symm))

lemma transfer_subRefute {A B k nu : ℕ} (π : List (ℕ × ℕ))
    (hm : reindexCells π A = B)
    (ht : reindexCells π (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hi : (avM A).image (reindexCells π) ⊆ avM B)
    (h : SubRefute B k nu) : SubRefute A k nu := by
  intro bad
  have moved := build_reindex bad π
  rw [hm, ht] at moved
  exact h (build_subset moved hi)

def lanes_0 : List (ℕ × ℕ) := []
def inpw_0 : List W := mkInpw 116508 82696 lanes_0
abbrev fn_0 (k nu : ℕ) (s : St) : Bool := !noptF 116508 82696 33812 1048575 0 k nu s.ls s.pz s.ws
abbrev rs_0 : List St := ((enumerateSublists inpw_0).filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev listedRoots_0 : List St := rootsFromMasks inpw_0 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_2 : List (ℕ × ℕ) := []
def inpw_2 : List W := mkInpw 216372 82208 lanes_2
abbrev fn_2 (k nu : ℕ) (s : St) : Bool := !noptF 216372 82208 134164 1048575 0 k nu s.ls s.pz s.ws
abbrev rs_2 : List St := ((enumerateSublists inpw_2).filter (okRoot 1048575 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev listedRoots_2 : List St := rootsFromMasks inpw_2 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_5 : List (ℕ × ℕ) := []
def inpw_5 : List W := mkInpw 7456512 6374144 lanes_5
abbrev fn_5 (k nu : ℕ) (s : St) : Bool := !noptF 7456512 6374144 1082368 262143 0 k nu s.ls s.pz s.ws
abbrev rs_5 : List St := ((enumerateSublists inpw_5).filter (okRoot 262143 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev listedRoots_5 : List St := rootsFromMasks inpw_5 0 [27, 29, 30, 43, 45, 46, 51, 53, 54, 63]

def lanes_10 : List (ℕ × ℕ) := []
def inpw_10 : List W := mkInpw 647495718 67633184 lanes_10
abbrev fn_10 (k nu : ℕ) (s : St) : Bool := !noptF 647495718 67633184 579862534 262143 0 k nu s.ls s.pz s.ws
abbrev rs_10 : List St := ((enumerateSublists inpw_10).filter (okRoot 262143 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev listedRoots_10 : List St := rootsFromMasks inpw_10 0 []

def lanes_15 : List (ℕ × ℕ) := []
def inpw_15 : List W := mkInpw 47244643116 808 lanes_15
abbrev fn_15 (k nu : ℕ) (s : St) : Bool := !noptF 47244643116 808 47244642308 1048575 0 k nu s.ls s.pz s.ws
abbrev rs_15 : List St := ((enumerateSublists inpw_15).filter (okRoot 1048575 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
abbrev listedRoots_15 : List St := rootsFromMasks inpw_15 0 [43, 59]

def lanes_16 : List (ℕ × ℕ) := [(0x2cb2c, 6)]
def inpw_16 : List W := mkInpw 249660 82728 lanes_16
abbrev fn_16 (k nu : ℕ) (s : St) : Bool := !noptF 249660 82728 166932 68719476735 32 k nu s.ls s.pz s.ws
abbrev rs_16 : List St := ((enumerateSublists inpw_16).filter (okRoot 68719476735 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev listedRoots_16 : List St := rootsFromMasks inpw_16 33 [59, 61, 62, 63, 91, 93, 94, 95, 107, 109, 110, 111, 115, 117, 118, 119, 123, 125, 126, 127]

def lanes_17 : List (ℕ × ℕ) := [(0x38e380, 6)]
def inpw_17 : List W := mkInpw 3728270 2638600 lanes_17
abbrev fn_17 (k nu : ℕ) (s : St) : Bool := !noptF 3728270 2638600 1089670 68719476735 32 k nu s.ls s.pz s.ws
abbrev rs_17 : List St := ((enumerateSublists inpw_17).filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_17 : List St := rootsFromMasks inpw_17 32 [62, 94, 110]

def lanes_18 : List (ℕ × ℕ) := [(0x1c71c, 6)]
def inpw_18 : List W := mkInpw 7456540 6374152 lanes_18
abbrev fn_18 (k nu : ℕ) (s : St) : Bool := !noptF 7456540 6374152 1082388 34359738367 32 k nu s.ls s.pz s.ws
abbrev rs_18 : List St := ((enumerateSublists inpw_18).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_18 : List St := rootsFromMasks inpw_18 32 [55, 87, 103]

def lanes_21 : List (ℕ × ℕ) := [(0x34d34, 6)]
def inpw_21 : List W := mkInpw 13847860 4276512 lanes_21
abbrev fn_21 (k nu : ℕ) (s : St) : Bool := !noptF 13847860 4276512 9571348 34359738367 32 k nu s.ls s.pz s.ws
abbrev rs_21 : List St := ((enumerateSublists inpw_21).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_21 : List St := rootsFromMasks inpw_21 32 [55, 87, 103]

def lanes_22 : List (ℕ × ℕ) := [(0xd34034, 6)]
def inpw_22 : List W := mkInpw 14110773 4542497 lanes_22
abbrev fn_22 (k nu : ℕ) (s : St) : Bool := !noptF 14110773 4542497 9568276 34359738367 32 k nu s.ls s.pz s.ws
abbrev rs_22 : List St := ((enumerateSublists inpw_22).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_22 : List St := rootsFromMasks inpw_22 32 [115, 117, 118, 119]

def lanes_25 : List (ℕ × ℕ) := [(0x71c700, 6)]
def inpw_25 : List W := mkInpw 15978240 6374144 lanes_25
abbrev fn_25 (k nu : ℕ) (s : St) : Bool := !noptF 15978240 6374144 9604096 68719476735 32 k nu s.ls s.pz s.ws
abbrev rs_25 : List St := ((enumerateSublists inpw_25).filter (okRoot 68719476735 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_25 : List St := rootsFromMasks inpw_25 32 [59, 61, 62, 63]

def lanes_27 : List (ℕ × ℕ) := [(0x1c71c, 6)]
def inpw_27 : List W := mkInpw 469878556 469844744 lanes_27
abbrev fn_27 (k nu : ℕ) (s : St) : Bool := !noptF 469878556 469844744 33812 4294967295 32 k nu s.ls s.pz s.ws
abbrev rs_27 : List St := ((enumerateSublists inpw_27).filter (okRoot 4294967295 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_27 : List St := rootsFromMasks inpw_27 32 [55, 87, 103, 119]

def lanes_31 : List (ℕ × ℕ) := [(0x26980026, 5)]
def inpw_31 : List W := mkInpw 783810606 203948072 lanes_31
abbrev fn_31 (k nu : ℕ) (s : St) : Bool := !noptF 783810606 203948072 579862534 68719476735 32 k nu s.ls s.pz s.ws
abbrev rs_31 : List St := ((enumerateSublists inpw_31).filter (okRoot 68719476735 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_31 : List St := rootsFromMasks inpw_31 32 []

def lanes_35 : List (ℕ × ℕ) := [(0x2c02c02c, 6)]
def inpw_35 : List W := mkInpw 1006878780 469844008 lanes_35
abbrev fn_35 (k nu : ℕ) (s : St) : Bool := !noptF 1006878780 469844008 537034772 34359738367 32 k nu s.ls s.pz s.ws
abbrev rs_35 : List St := ((enumerateSublists inpw_35).filter (okRoot 34359738367 32 32 6)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_35 : List St := rootsFromMasks inpw_35 32 [83, 85, 86, 87, 91, 93, 94]

def lanes_37 : List (ℕ × ℕ) := [(0xb00000b2c, 5)]
def inpw_37 : List W := mkInpw 47256177452 2097960 lanes_37
abbrev fn_37 (k nu : ℕ) (s : St) : Bool := !noptF 47256177452 2097960 47254079492 34359738367 32 k nu s.ls s.pz s.ws
abbrev rs_37 : List St := ((enumerateSublists inpw_37).filter (okRoot 34359738367 32 32 5)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_37 : List St := rootsFromMasks inpw_37 32 [91]

def lanes_38 : List (ℕ × ℕ) := [(0x3cf3c, 8)]
def inpw_38 : List W := mkInpw 253821 86889 lanes_38
abbrev fn_38 (k nu : ℕ) (s : St) : Bool := !noptF 253821 86889 166932 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_38 : List St := ((enumerateSublists inpw_38).filter (okRoot 0x3fffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_38 : List St := rootsFromMasks inpw_38 32 [243, 245, 246, 247]

def lanes_40 : List (ℕ × ℕ) := [(0x71c71c, 7)]
def inpw_40 : List W := mkInpw 477218588 476136200 lanes_40
abbrev fn_40 (k nu : ℕ) (s : St) : Bool := !noptF 477218588 476136200 1082388 0x3ffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_40 : List St := ((enumerateSublists inpw_40).filter (okRoot 0x3ffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_40 : List St := rootsFromMasks inpw_40 32 [111, 175, 207, 239]

def lanes_41 : List (ℕ × ℕ) := [(0xd34d34, 7)]
def inpw_41 : List W := mkInpw 886263092 339820832 lanes_41
abbrev fn_41 (k nu : ℕ) (s : St) : Bool := !noptF 886263092 339820832 546442260 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_41 : List St := ((enumerateSublists inpw_41).filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_41 : List St := rootsFromMasks inpw_41 32 [107, 111, 171, 175, 203, 207, 235]

def lanes_42 : List (ℕ × ℕ) := [(0x3c03c03c, 7)]
def inpw_42 : List W := mkInpw 1040441406 469844008 lanes_42
abbrev fn_42 (k nu : ℕ) (s : St) : Bool := !noptF 1040441406 469844008 570597398 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_42 : List St := ((enumerateSublists inpw_42).filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_42 : List St := rootsFromMasks inpw_42 32 [243, 245, 246, 247]

def lanes_44 : List (ℕ × ℕ) := [(0x71c71c, 7)]
def inpw_44 : List W := mkInpw 30072227612 6374152 lanes_44
abbrev fn_44 (k nu : ℕ) (s : St) : Bool := !noptF 30072227612 6374152 30065853460 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_44 : List St := ((enumerateSublists inpw_44).filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_44 : List St := rootsFromMasks inpw_44 32 [111, 175, 207, 239]

def lanes_45 : List (ℕ × ℕ) := [(0x1c01c71c, 7)]
def inpw_45 : List W := mkInpw 30534649628 469844744 lanes_45
abbrev fn_45 (k nu : ℕ) (s : St) : Bool := !noptF 30534649628 469844744 30064804884 0xffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_45 : List St := ((enumerateSublists inpw_45).filter (okRoot 0xffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_45 : List St := rootsFromMasks inpw_45 32 [111, 175, 207, 239]

def lanes_47 : List (ℕ × ℕ) := [(0x2cb2c02c, 7)]
def inpw_47 : List W := mkInpw 47994552364 203440168 lanes_47
abbrev fn_47 (k nu : ℕ) (s : St) : Bool := !noptF 47994552364 203440168 47791112196 0x3fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_47 : List St := ((enumerateSublists inpw_47).filter (okRoot 0x3fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_47 : List St := rootsFromMasks inpw_47 32 [111, 175, 207, 239]

def lanes_49 : List (ℕ × ℕ) := [(0x71c71c, 7)]
def inpw_49 : List W := mkInpw 7722845 6640457 lanes_49
abbrev fn_49 (k nu : ℕ) (s : St) : Bool := !noptF 7722845 6640457 1082388 0x7fffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_49 : List St := ((enumerateSublists inpw_49).filter (okRoot 0x7fffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_49 : List St := rootsFromMasks inpw_49 32 [231, 235, 237, 238, 239]

def lanes_52 : List (ℕ × ℕ) := [(0xf3c03c, 8), (0x3cf3c, 8), (0xb2cb2c, 7), (0xe38e38, 7), (0x71c71c, 7), (0xd34d34, 7), (0xf3cf00, 7), (0x71c700, 6), (0xd34034, 6), (0x71c01c, 6), (0x34d34, 6), (0x1c71c, 6), (0xe38038, 6), (0x2cb2c, 6)]
def inpw_52 : List W :=
  [packedInput 60 65535 0x303030303030303 4466765987840 0,
   packedInput 3840 4294901760 0xc0c0c0c0c0c0c0c 0x1000041000000000001 0,
   packedInput 245760 0xffff00000000 0x3030303030303030 0 0,
   packedInput 15728640 0xffff000000000000 0xc0c0c0c0c0c0c0c0 0x40041000000000000040 0,
   packedInput 1065220 1095233372160 0x4141414141414141 0x1000000000000040000 0,
   packedInput 2130440 0xff0000ff0000ff 0x1010101010101010 0x1001000040000000 0,
   packedInput 4260880 0xff00ff0000000000 0x606060606060606 0x40000000000000001000 0,
   packedInput 8521760 65280 0xa8a8a8a8a8a8a8a8 0x40040040001000000 0]
abbrev fn_52 (k nu : ℕ) (s : St) : Bool := !noptF 15978300 6374184 9604116 0xffffffffffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_52 : List St := ((enumerateSublists inpw_52).filter (okRoot 0xffffffffffffffff 0x820820820820820820820 0x8e38e38e38e28a28a2861 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38e38e28a28a2861 (sumC l), l⟩)
abbrev listedRoots_52 : List St := rootsFromMasks inpw_52 0x8e38e38e38e28a28a2861 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_53 : List (ℕ × ℕ) := [(0x1c01c71c, 7)]
def inpw_53 : List W := mkInpw 503441310 469844744 lanes_53
abbrev fn_53 (k nu : ℕ) (s : St) : Bool := !noptF 503441310 469844744 33596566 0xffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_53 : List St := ((enumerateSublists inpw_53).filter (okRoot 0xffffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_53 : List St := rootsFromMasks inpw_53 32 [231, 235, 237, 238, 239]

def lanes_54 : List (ℕ × ℕ) := [(0x79e780, 7), (0x1e780780, 7), (0xe38e000, 6), (0x16580580, 6), (0x71c700, 6), (0x38e380, 6)]
def inpw_54 : List W := mkInpw 511305600 476660480 lanes_54
abbrev fn_54 (k nu : ℕ) (s : St) : Bool := !noptF 511305600 476660480 34645120 0xfffffffffffffff 34905131040 k nu s.ls s.pz s.ws
abbrev rs_54 : List St := ((enumerateSublists inpw_54).filter (okRoot 0xfffffffffffffff 34905131040 37086701665 8)).map (fun l => ⟨0, Nat.sub 37086701665 (sumC l), l⟩)
abbrev listedRoots_54 : List St := rootsFromMasks inpw_54 37086701665 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_55 : List (ℕ × ℕ) := [(0x2cb2c02c, 7), (0xe38e00e, 7), (0xe38e000, 6), (0x2c02c02c, 6), (0x2eb8002e, 6), (0x26980026, 5)]
def inpw_55 : List W :=
  [packedInput 46 262143 0xc06030180c0603 4096 0,
   packedInput 188416 133955584 0x70381c0e070381c 1090519040 0,
   packedInput 12058624 0x1ffff8000000 0x180c06030180c060 262144 0,
   packedInput 771751936 0x7fffe00000000000 0x6030180c06030180 0 0,
   packedInput 34086914 68585259008 0x2150a8542a150a85 262145 0,
   packedInput 68173828 0x3fe00007fc0000 0x884422110884422 0 0,
   packedInput 136347656 0x7fc01ff0000001ff 0x201008040201008 1073741824 0,
   packedInput 545390624 261632 0x542a150a8542a150 4160 0]
abbrev fn_55 (k nu : ℕ) (s : St) : Bool := !noptF 783999022 203964456 580034566 0x7fffffffffffffff 34905131040 k nu s.ls s.pz s.ws
abbrev rs_55 : List St := ((enumerateSublists inpw_55).filter (okRoot 0x7fffffffffffffff 34905131040 38160443489 8)).map (fun l => ⟨0, Nat.sub 38160443489 (sumC l), l⟩)
abbrev listedRoots_55 : List St := rootsFromMasks inpw_55 38160443489 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_56 : List (ℕ × ℕ) := [(0x36d80036, 7), (0x16580580, 6), (0x34d00d34, 7), (0x34000d34, 6), (0x32c80032, 6), (0x34d00034, 6), (0x26980026, 5)]
def inpw_56 : List W := mkInpw 920128950 340263200 lanes_56
abbrev fn_56 (k nu : ℕ) (s : St) : Bool := !noptF 920128950 340263200 579865750 0xfffffffffffffff 2233928386592 k nu s.ls s.pz s.ws
abbrev rs_56 : List St := ((enumerateSublists inpw_56).filter (okRoot 0xfffffffffffffff 2233928386592 2442268383393 8)).map (fun l => ⟨0, Nat.sub 2442268383393 (sumC l), l⟩)
abbrev listedRoots_56 : List St := rootsFromMasks inpw_56 2442268383393 [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255]

def lanes_57 : List (ℕ × ℕ) := [(0x3cf3c, 8)]
def inpw_57 : List W := mkInpw 1006882620 469844776 lanes_57
abbrev fn_57 (k nu : ℕ) (s : St) : Bool := !noptF 1006882620 469844776 537037844 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_57 : List St := ((enumerateSublists inpw_57).filter (okRoot 0x7fffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_57 : List St := rootsFromMasks inpw_57 32 [119, 183, 215, 231, 247]

def lanes_58 : List (ℕ × ℕ) := [(0x34d00d34, 7)]
def inpw_58 : List W := mkInpw 1022365500 476054312 lanes_58
abbrev fn_58 (k nu : ℕ) (s : St) : Bool := !noptF 1022365500 476054312 546311188 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_58 : List St := ((enumerateSublists inpw_58).filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_58 : List St := rootsFromMasks inpw_58 32 [215, 219, 221, 222, 223]

def lanes_60 : List (ℕ × ℕ) := [(0x79e780, 7)]
def inpw_60 : List W := mkInpw 32220243840 6898432 lanes_60
abbrev fn_60 (k nu : ℕ) (s : St) : Bool := !noptF 32220243840 6898432 32213345408 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_60 : List St := ((enumerateSublists inpw_60).filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_60 : List St := rootsFromMasks inpw_60 32 [119, 183, 215, 231, 247]

def lanes_63 : List (ℕ × ℕ) := [(0xb00b00b2c, 6)]
def inpw_63 : List W := mkInpw 64440241980 6292264 lanes_63
abbrev fn_63 (k nu : ℕ) (s : St) : Bool := !noptF 64440241980 6292264 64433949716 0xfffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_63 : List St := ((enumerateSublists inpw_63).filter (okRoot 0xfffffffffffffff 32 33 7)).map (fun l => ⟨0, Nat.sub 33 (sumC l), l⟩)
abbrev listedRoots_63 : List St := rootsFromMasks inpw_63 33 [119, 123, 125, 126, 183, 187, 189, 190, 215, 219, 221, 222, 223, 231, 235, 237, 238, 247, 255]

def lanes_64 : List (ℕ × ℕ) := [(0x3c000f3c, 7)]
def inpw_64 : List W := mkInpw 65431146300 469762856 lanes_64
abbrev fn_64 (k nu : ℕ) (s : St) : Bool := !noptF 65431146300 469762856 64961383444 0x7fffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_64 : List St := ((enumerateSublists inpw_64).filter (okRoot 0x7fffffffffffffff 32 32 7)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_64 : List St := rootsFromMasks inpw_64 32 [119, 183, 215, 231, 247]

def lanes_66 : List (ℕ × ℕ) := [(0x1c71c71c, 8)]
def inpw_66 : List W := mkInpw 30541989660 476136200 lanes_66
abbrev fn_66 (k nu : ℕ) (s : St) : Bool := !noptF 30541989660 476136200 30065853460 0xffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_66 : List St := ((enumerateSublists inpw_66).filter (okRoot 0xffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_66 : List St := rootsFromMasks inpw_66 32 [223, 351, 415, 479]

def lanes_67 : List (ℕ × ℕ) := [(0xf3cf3c, 10), (0xf7d03d, 9), (0x3df7d, 9), (0x75d75d, 8), (0xd75035, 7), (0xf3c03c, 8), (0x3cf3c, 8), (0xe38e38, 7), (0xd34d34, 7), (0xb2cb2c, 7), (0x71c71c, 7), (0xf3cf00, 7), (0x71c700, 6), (0xe38038, 6), (0xd34034, 6), (0x71c01c, 6), (0x34d34, 6), (0x2cb2c, 6), (0x1c71c, 6)]
def inpw_67 : List W :=
  [packedInput 61 16777215 0x30303030303030303030303 0x1040000000000000000 0,
   packedInput 3904 0xffffff000000 0xc0c0c0c0c0c0c0c0c0c0c0c 0x41040000000000041000040 0,
   packedInput 249856 0xffffff000000000000 0x303030303030303030303030 0 0,
   packedInput 15990784 0xffffff000000000000000000 0xc0c0c0c0c0c0c0c0c0c0c0c0 0x1041000000000000001000001000 0,
   packedInput 266305 0xff0000ff0000ff0000ff 0 0x1041041041041041041040000001 0,
   packedInput 1065220 0xff0000ff00000000 0x414141414141414141414141 0x40000000040000000000 0,
   packedInput 2130440 0xff00000000ff000000ff00 0x101010101010101010101010 0x1001000000001000001000000 0,
   packedInput 4260880 0xff0000ff0000000000000000 0x60606060606060606060606 0x40000000000040000000000000 0,
   packedInput 8521760 16711680 0xa8a8a8a8a8a8a8a8a8a8a8a8 0x1000040001001000000000040000 0]
abbrev fn_67 (k nu : ℕ) (s : St) : Bool := !noptF 16244605 6640489 9604116 0xffffffffffffffffffffffff 0x20820820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_67 : List St := ((enumerateSublists inpw_67).filter (okRoot 0xffffffffffffffffffffffff 0x20820820820820820820820820820 0x249249249248e38e38e28a38a1860 10)).map (fun l => ⟨0, Nat.sub 0x249249249248e38e38e28a38a1860 (sumC l), l⟩)
abbrev listedRoots_67 : List St := rootsFromMasks inpw_67 0x249249249248e38e38e28a38a1860 [487, 491, 493, 494, 495]

namespace Branch67_0

def w0 : W := packedInput 3965 0xffffffffffff 0xf0f0f0f0f0f0f0f0f0f0f0f 0 0
def w1 : W := packedInput 61 16777215 0x30303030303030303030303 0x1040000000000000000 0
def w2 : W := packedInput 249856 0xffffff000000000000 0x303030303030303030303030 0 0
def w3 : W := packedInput 1065220 0xff0000ff00000000 0x414141414141414141414141 0x40000000040000000000 0
def w4 : W := packedInput 2130440 0xff00000000ff000000ff00 0x101010101010101010101010 0x1001000000001000001000000 0
def w5 : W := packedInput 4260880 0xff0000ff0000000000000000 0x60606060606060606060606 0x40000000000040000000000000 0
def w6 : W := packedInput 8521760 16711680 0xa8a8a8a8a8a8a8a8a8a8a8a8 0x1000040001001000000000040000 0
def w7 : W := packedInput 249917 0xffffff000000ffffff 0x333333333333333333333333 0 0
def w8 : W := packedInput 3904 0xffffff000000 0xc0c0c0c0c0c0c0c0c0c0c0c 0x41040000000000041000040 0
def w9 : W := packedInput 4 0 0x10101010101010101010101 0x41040000040000000000 0
def w10 : W := packedInput 1065277 0xff0000ff00ffffff 0x434343434343434343434343 0 0
def w11 : W := packedInput 2130493 0xff00000000ff0000ffffff 0x131313131313131313131313 0 0
def w12 : W := packedInput 16 0 0x20202020202020202020202 0x40000001040040000000000000 0
def w13 : W := packedInput 4260925 0xff0000ff0000000000ffffff 0x70707070707070707070707 0 0
def w14 : W := packedInput 8521789 16777215 0xabababababababababababab 0x1000000000000000000 0
def w15 : W := packedInput 253760 0xffffffffffff000000 0x3c3c3c3c3c3c3c3c3c3c3c3c 0 0
def w16 : W := packedInput 2133832 0xff00000000ffffff00ff00 0x1c1c1c1c1c1c1c1c1c1c1c1c 0x1000000000000001000000 0
def w17 : W := packedInput 8523616 0xffffffff0000 0xacacacacacacacacacacacac 0x40000000000000000000000 0
def w18 : W := packedInput 16384 0xff00000000000000 0 0x40000000040000000000 0
def w19 : W := packedInput 1298692 0xffffff00ff00000000 0x717171717171717171717171 0 0
def w20 : W := packedInput 32768 0 0x101010101010101010101010 0x1001000000001000001000000 0
def w21 : W := packedInput 2347528 0xff00ffffffff000000ff00 0x303030303030303030303030 0 0
def w22 : W := packedInput 65536 0xff0000000000000000 0 0x40000000000040000000000000 0
def w23 : W := packedInput 4445200 0xff0000ffffff000000000000 0x363636363636363636363636 0 0
def w24 : W := packedInput 8640544 0xffffff000000ff0000 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w25 : W := packedInput 3195660 0xff0000ff00ffff0000ff00 0x515151515151515151515151 0 0
def w26 : W := packedInput 5326100 0xff0000ffff0000ff00000000 0x474747474747474747474747 0 0
def w27 : W := packedInput 9586980 0xff0000ff00ff0000 0xe9e9e9e9e9e9e9e9e9e9e9e9 0 0
def w28 : W := packedInput 6391320 0xffff00ff0000ff000000ff00 0x161616161616161616161616 0 0
def w29 : W := packedInput 10652200 0xff00000000ff0000ffff00 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w30 : W := packedInput 12782640 0xff0000ff0000000000ff0000 0xaeaeaeaeaeaeaeaeaeaeaeae 0 0
def w31 : W := packedInput 16244544 0xffffffffffffffffff000000 0xfcfcfcfcfcfcfcfcfcfcfcfc 0 0x1040000000000000000
def w32 : W := packedInput 15994749 0xffffff000000ffffffffffff 0xcfcfcfcfcfcfcfcfcfcfcfcf 0 0
def w33 : W := packedInput 15179385 0xffffffff00ffff00ffffffff 0xbebebebebebebebebebebebe 0 0x40000000040000000000
def w34 : W := packedInput 14114165 0xff00ffffffff00ffffff00ff 0xefefefefefefefefefefefef 0 0x1001000000001000001000000
def w35 : W := packedInput 11983725 0xffff00ffffffffffffffff 0xf9f9f9f9f9f9f9f9f9f9f9f9 0 0x40000000000040000000000000
def w36 : W := packedInput 7722845 0xffffffffffffffffff00ffff 0x575757575757575757575757 0 0x1000040001001000000000040000

def statesB : List St :=
  [⟨3965,0x238e38a28a18628a28a2861861820,[w0,w1,w2,w3,w4,w5,w6]⟩,
   ⟨249917,0x238e38a28a18628a28a2861861820,[w7,w1,w8,w3,w4,w5,w6]⟩,
   ⟨249917,0x238e38a28a28a28a28a2861861820,[w7,w2,w8,w3,w4,w5,w6]⟩,
   ⟨249917,0x238e38a28a18628a28a2861861820,[w7,w1,w2,w8,w3,w4,w5,w6]⟩,
   ⟨4,0x238e38a28208228a2822861861820,[w9,w1,w3,w8,w2,w4,w5,w6]⟩,
   ⟨1065277,0x238e38a28628a28a2862861861820,[w10,w3,w8,w2,w4,w5,w6]⟩,
   ⟨1065277,0x238e38a28618628a2862861861820,[w10,w1,w3,w8,w2,w4,w5,w6]⟩,
   ⟨2130493,0x238e38a28a28a28a28a2861861820,[w11,w8,w2,w3,w5,w6]⟩,
   ⟨2130493,0x238e38a28a18628a28a2861861820,[w11,w1,w8,w2,w3,w5,w6]⟩,
   ⟨2130493,0x238e28a18a28a28a18a2860861820,[w11,w4,w8,w2,w3,w5,w6]⟩,
   ⟨2130493,0x238e28a18a18628a18a2860861820,[w11,w1,w4,w8,w2,w3,w5,w6]⟩,
   ⟨16,0x238638a28a08228228a2861861820,[w12,w1,w5,w8,w2,w3,w4,w6]⟩,
   ⟨4260925,0x238a38a28a18628628a2861861820,[w13,w1,w5,w8,w2,w3,w4,w6]⟩,
   ⟨8521789,0x238e38a28a18628a28a2861861820,[w14,w1,w8,w2,w3,w4,w5]⟩,
   ⟨8521789,0x228e38628a08618a28a2861821820,[w14,w1,w6,w8,w2,w3,w4,w5]⟩,
   ⟨253760,0x238e38a28a28a28a28a2861861820,[w15,w2,w1,w3,w4,w5,w6]⟩,
   ⟨2133832,0x238e38a28a28a28a28a2861861820,[w16,w1,w2,w3,w5,w6]⟩,
   ⟨2133832,0x238e28a18a28a28a18a2860861820,[w16,w4,w1,w2,w3,w5,w6]⟩,
   ⟨8523616,0x228e38628a18a18a28a2861821820,[w17,w6,w1,w2,w3,w4,w5]⟩,
   ⟨16384,0x238e38a28228a28a2822861861820,[w18,w2,w3,w1,w8,w4,w5,w6]⟩,
   ⟨1298692,0x238e38a28a28a28a28a2861861820,[w19,w2,w1,w8,w4,w5,w6]⟩,
   ⟨1298692,0x238e38a28628a28a2862861861820,[w19,w2,w3,w1,w8,w4,w5,w6]⟩,
   ⟨32768,0x238e28a18a28a28a18a2860861820,[w20,w2,w1,w8,w3,w5,w6]⟩,
   ⟨2347528,0x238e28a18a28a28a18a2860861820,[w21,w2,w4,w1,w8,w3,w5,w6]⟩,
   ⟨65536,0x238638a28a28a28228a2861861820,[w22,w2,w5,w1,w8,w3,w4,w6]⟩,
   ⟨4445200,0x238e38a28a28a28a28a2861861820,[w23,w1,w8,w3,w4,w6]⟩,
   ⟨4445200,0x238e38a28a28a28a28a2861861820,[w23,w2,w1,w8,w3,w4,w6]⟩,
   ⟨4445200,0x238a38a28a28a28628a2861861820,[w23,w5,w1,w8,w3,w4,w6]⟩,
   ⟨4445200,0x238a38a28a28a28628a2861861820,[w23,w2,w5,w1,w8,w3,w4,w6]⟩,
   ⟨8640544,0x228e38628a18a18a28a2861821820,[w24,w6,w1,w8,w3,w4,w5]⟩,
   ⟨8640544,0x228e38628a18a18a28a2861821820,[w24,w2,w6,w1,w8,w3,w4,w5]⟩,
   ⟨3195660,0x238e38a28628a28a2862861861820,[w25,w3,w1,w8,w2,w5,w6]⟩,
   ⟨3195660,0x238e28a18a28a28a18a2860861820,[w25,w4,w1,w8,w2,w5,w6]⟩,
   ⟨3195660,0x238e28a18628a28a1862860861820,[w25,w3,w4,w1,w8,w2,w5,w6]⟩,
   ⟨5326100,0x238e38a28628a28a2862861861820,[w26,w3,w1,w8,w2,w4,w6]⟩,
   ⟨5326100,0x238a38a28a28a28628a2861861820,[w26,w5,w1,w8,w2,w4,w6]⟩,
   ⟨5326100,0x238a38a28628a2862862861861820,[w26,w3,w5,w1,w8,w2,w4,w6]⟩,
   ⟨9586980,0x238e38a28628a28a2862861861820,[w27,w3,w1,w8,w2,w4,w5]⟩,
   ⟨9586980,0x228e38628a18a18a28a2861821820,[w27,w6,w1,w8,w2,w4,w5]⟩,
   ⟨9586980,0x228e38628618a18a2862861821820,[w27,w3,w6,w1,w8,w2,w4,w5]⟩,
   ⟨6391320,0x238e28a18a28a28a18a2860861820,[w28,w4,w1,w8,w2,w3,w6]⟩,
   ⟨6391320,0x238a38a28a28a28628a2861861820,[w28,w5,w1,w8,w2,w3,w6]⟩,
   ⟨6391320,0x238a28a18a28a28618a2860861820,[w28,w4,w5,w1,w8,w2,w3,w6]⟩,
   ⟨10652200,0x238e28a18a28a28a18a2860861820,[w29,w4,w1,w8,w2,w3,w5]⟩,
   ⟨10652200,0x228e38628a18a18a28a2861821820,[w29,w6,w1,w8,w2,w3,w5]⟩,
   ⟨10652200,0x228e28618a18a18a18a2860821820,[w29,w4,w6,w1,w8,w2,w3,w5]⟩,
   ⟨12782640,0x238a38a28a28a28628a2861861820,[w30,w5,w1,w8,w2,w3,w4]⟩,
   ⟨12782640,0x228e38628a18a18a28a2861821820,[w30,w6,w1,w8,w2,w3,w4]⟩,
   ⟨12782640,0x228a38628a18a18628a2861821820,[w30,w5,w6,w1,w8,w2,w3,w4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumB : ((listedRoots_67.drop 0).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesB := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validB : (((listedRoots_67.drop 0).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 1) = true := by
  rw [enumB]
  exact all_of_pieces statesB (fn_67 9 1) [4, 3, 1, 7, 1, 1, 3, 5, 4, 4, 14, 2] (by
      simp only [PieceProofs]
      repeat' apply And.intro
      all_goals decide +kernel)

def statesU : List St :=
  [⟨16244544,0x238e38a28a18628a28a2861861820,[w31,w8,w2,w3,w4,w5,w6]⟩,
   ⟨16244544,0x238e38a28a08228a28a2861861820,[w31,w1,w8,w2,w3,w4,w5,w6]⟩,
   ⟨15994749,0x238e38a28a28a28a28a2861861820,[w32,w1,w8,w3,w4,w5,w6]⟩,
   ⟨15994749,0x238e38a28a28a28a28a2861861820,[w32,w2,w1,w8,w3,w4,w5,w6]⟩,
   ⟨15179385,0x238e38a28628a28a2862861861820,[w33,w1,w8,w2,w4,w5,w6]⟩,
   ⟨15179385,0x238e38a28228a28a2822861861820,[w33,w3,w1,w8,w2,w4,w5,w6]⟩,
   ⟨14114165,0x238e28a18a28a28a18a2860861820,[w34,w1,w8,w2,w3,w5,w6]⟩,
   ⟨11983725,0x238a38a28a28a28628a2861861820,[w35,w1,w8,w2,w3,w4,w6]⟩,
   ⟨11983725,0x238638a28a28a28228a2861861820,[w35,w5,w1,w8,w2,w3,w4,w6]⟩,
   ⟨7722845,0x228e38628a18a18a28a2861821820,[w36,w1,w8,w2,w3,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumU : ((listedRoots_67.drop 0).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesU := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validU : (((listedRoots_67.drop 0).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 0) = true := by
  rw [enumU]
  exact all_of_pieces statesU (fn_67 9 0) [10] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma doneRoot : ((listedRoots_67.drop 0).take 1).all (fn_67 10 1) = true :=
  expand_refute 16244605 6640489 9604116 0xffffffffffffffffffffffff 0x20820820820820820820820820820 7 1 ((listedRoots_67.drop 0).take 1) (by decide +kernel) validB validU

end Branch67_0

namespace Branch67_2

def w0 : W := packedInput 249917 0xffffff000000ffffff 0x333333333333333333333333 0 0
def w1 : W := packedInput 61 16777215 0x30303030303030303030303 0x1040000000000000000 0
def w2 : W := packedInput 15990784 0xffffff000000000000000000 0xc0c0c0c0c0c0c0c0c0c0c0c0 0x1041000000000000001000001000 0
def w3 : W := packedInput 1065220 0xff0000ff00000000 0x414141414141414141414141 0x40000000040000000000 0
def w4 : W := packedInput 2130440 0xff00000000ff000000ff00 0x101010101010101010101010 0x1001000000001000001000000 0
def w5 : W := packedInput 4260880 0xff0000ff0000000000000000 0x60606060606060606060606 0x40000000000040000000000000 0
def w6 : W := packedInput 8521760 16711680 0xa8a8a8a8a8a8a8a8a8a8a8a8 0x1000040001001000000000040000 0
def w7 : W := packedInput 249856 0xffffff000000000000 0x303030303030303030303030 0 0
def w8 : W := packedInput 15990845 0xffffff000000000000ffffff 0xc3c3c3c3c3c3c3c3c3c3c3c3 0 0
def w9 : W := packedInput 4 0 0x10101010101010101010101 0x41040000040000000000 0
def w10 : W := packedInput 1065277 0xff0000ff00ffffff 0x434343434343434343434343 0 0
def w11 : W := packedInput 8 65280 0 0x1001001040001000001000000 0
def w12 : W := packedInput 2130493 0xff00000000ff0000ffffff 0x131313131313131313131313 0 0
def w13 : W := packedInput 16 0 0x20202020202020202020202 0x40000001040040000000000000 0
def w14 : W := packedInput 4260925 0xff0000ff0000000000ffffff 0x70707070707070707070707 0 0
def w15 : W := packedInput 8521789 16777215 0xabababababababababababab 0x1000000000000000000 0
def w16 : W := packedInput 16240640 0xffffffffffff000000000000 0xf0f0f0f0f0f0f0f0f0f0f0f0 0 0
def w17 : W := packedInput 16384 0xff00000000000000 0 0x40000000040000000000 0
def w18 : W := packedInput 1298692 0xffffff00ff00000000 0x717171717171717171717171 0 0
def w19 : W := packedInput 32768 0 0x101010101010101010101010 0x1001000000001000001000000 0
def w20 : W := packedInput 2347528 0xff00ffffffff000000ff00 0x303030303030303030303030 0 0
def w21 : W := packedInput 65536 0xff0000000000000000 0 0x40000000000040000000000000 0
def w22 : W := packedInput 4445200 0xff0000ffffff000000000000 0x363636363636363636363636 0 0
def w23 : W := packedInput 8640544 0xffffff000000ff0000 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w24 : W := packedInput 16024072 0xffffff000000ff000000ff00 0xd0d0d0d0d0d0d0d0d0d0d0d0 0x1000000000000000000000000 0
def w25 : W := packedInput 16123936 0xffffff000000000000ff0000 0xe8e8e8e8e8e8e8e8e8e8e8e8 0x1000000000000000000000000000 0
def w26 : W := packedInput 3195660 0xff0000ff00ffff0000ff00 0x515151515151515151515151 0 0
def w27 : W := packedInput 5326100 0xff0000ffff0000ff00000000 0x474747474747474747474747 0 0
def w28 : W := packedInput 9586980 0xff0000ff00ff0000 0xe9e9e9e9e9e9e9e9e9e9e9e9 0 0
def w29 : W := packedInput 6391320 0xffff00ff0000ff000000ff00 0x161616161616161616161616 0 0
def w30 : W := packedInput 10652200 0xff00000000ff0000ffff00 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w31 : W := packedInput 12782640 0xff0000ff0000000000ff0000 0xaeaeaeaeaeaeaeaeaeaeaeae 0 0
def w32 : W := packedInput 16244544 0xffffffffffffffffff000000 0xfcfcfcfcfcfcfcfcfcfcfcfc 0 0x1040000000000000000
def w33 : W := packedInput 15994749 0xffffff000000ffffffffffff 0xcfcfcfcfcfcfcfcfcfcfcfcf 0 0
def w34 : W := packedInput 15179385 0xffffffff00ffff00ffffffff 0xbebebebebebebebebebebebe 0 0x40000000040000000000
def w35 : W := packedInput 14114165 0xff00ffffffff00ffffff00ff 0xefefefefefefefefefefefef 0 0x1001000000001000001000000
def w36 : W := packedInput 11983725 0xffff00ffffffffffffffff 0xf9f9f9f9f9f9f9f9f9f9f9f9 0 0x40000000000040000000000000
def w37 : W := packedInput 7722845 0xffffffffffffffffff00ffff 0x575757575757575757575757 0 0x1000040001001000000000040000

def statesB : List St :=
  [⟨249917,0x228a28e38e18628a28a18a2860860,[w0,w1,w2,w3,w4,w5,w6]⟩,
   ⟨249917,0x228a28e38e28a28a28a18a2860860,[w0,w7,w2,w3,w4,w5,w6]⟩,
   ⟨249917,0x228a28e38e18628a28a18a2860860,[w0,w1,w7,w2,w3,w4,w5,w6]⟩,
   ⟨15990845,0x228a28e38e18628a28a18a2860860,[w8,w1,w7,w3,w4,w5,w6]⟩,
   ⟨4,0x228a28e38608228a28218a2860860,[w9,w1,w3,w7,w2,w4,w5,w6]⟩,
   ⟨1065277,0x228a28e38a18628a28618a2860860,[w10,w1,w3,w7,w2,w4,w5,w6]⟩,
   ⟨8,0x228a08e18e08228a08a18a0860860,[w11,w1,w4,w7,w2,w3,w5,w6]⟩,
   ⟨2130493,0x228a28e38e28a28a28a18a2860860,[w12,w7,w2,w3,w5,w6]⟩,
   ⟨2130493,0x228a28e38e18628a28a18a2860860,[w12,w1,w7,w2,w3,w5,w6]⟩,
   ⟨2130493,0x228a18e28e28a28a18a18a1860860,[w12,w4,w7,w2,w3,w5,w6]⟩,
   ⟨2130493,0x228a18e28e18628a18a18a1860860,[w12,w1,w4,w7,w2,w3,w5,w6]⟩,
   ⟨16,0x228228e38e08228228a18a2860860,[w13,w1,w5,w7,w2,w3,w4,w6]⟩,
   ⟨4260925,0x228628e38e28a28628a18a2860860,[w14,w5,w7,w2,w3,w4,w6]⟩,
   ⟨4260925,0x228628e38e18628628a18a2860860,[w14,w1,w5,w7,w2,w3,w4,w6]⟩,
   ⟨8521789,0x228a28e38e18628a28a18a2860860,[w15,w1,w7,w2,w3,w4,w5]⟩,
   ⟨8521789,0x218a28a38e08618a28a18a2820860,[w15,w1,w6,w7,w2,w3,w4,w5]⟩,
   ⟨16240640,0x228a28e38e28a28a28a18a2860860,[w16,w7,w1,w3,w4,w5,w6]⟩,
   ⟨16384,0x228a28e38628a28a28218a2860860,[w17,w7,w3,w1,w2,w4,w5,w6]⟩,
   ⟨1298692,0x228a28e38e28a28a28a18a2860860,[w18,w1,w2,w4,w5,w6]⟩,
   ⟨1298692,0x228a28e38e28a28a28a18a2860860,[w18,w7,w1,w2,w4,w5,w6]⟩,
   ⟨1298692,0x228a28e38a28a28a28618a2860860,[w18,w3,w1,w2,w4,w5,w6]⟩,
   ⟨1298692,0x228a28e38a28a28a28618a2860860,[w18,w7,w3,w1,w2,w4,w5,w6]⟩,
   ⟨32768,0x228a18e28e28a28a18a18a1860860,[w19,w7,w1,w2,w3,w5,w6]⟩,
   ⟨32768,0x228a08e18e28a28a08a18a0860860,[w19,w7,w4,w1,w2,w3,w5,w6]⟩,
   ⟨2347528,0x228a18e28e28a28a18a18a1860860,[w20,w7,w4,w1,w2,w3,w5,w6]⟩,
   ⟨65536,0x228228e38e28a28228a18a2860860,[w21,w7,w5,w1,w2,w3,w4,w6]⟩,
   ⟨4445200,0x228a28e38e28a28a28a18a2860860,[w22,w7,w1,w2,w3,w4,w6]⟩,
   ⟨4445200,0x228628e38e28a28628a18a2860860,[w22,w7,w5,w1,w2,w3,w4,w6]⟩,
   ⟨8640544,0x218a28a38e18a18a28a18a2820860,[w23,w6,w1,w2,w3,w4,w5]⟩,
   ⟨8640544,0x218a28a38e18a18a28a18a2820860,[w23,w7,w6,w1,w2,w3,w4,w5]⟩,
   ⟨16024072,0x228a28e38e28a28a28a18a2860860,[w24,w1,w7,w3,w5,w6]⟩,
   ⟨16024072,0x228a18e28e28a28a18a18a1860860,[w24,w4,w1,w7,w3,w5,w6]⟩,
   ⟨16123936,0x218a28a38e18a18a28a18a2820860,[w25,w6,w1,w7,w3,w4,w5]⟩,
   ⟨3195660,0x228a28e38a28a28a28618a2860860,[w26,w3,w1,w7,w2,w5,w6]⟩,
   ⟨3195660,0x228a18e28e28a28a18a18a1860860,[w26,w4,w1,w7,w2,w5,w6]⟩,
   ⟨3195660,0x228a18e28a28a28a18618a1860860,[w26,w3,w4,w1,w7,w2,w5,w6]⟩,
   ⟨5326100,0x228a28e38a28a28a28618a2860860,[w27,w3,w1,w7,w2,w4,w6]⟩,
   ⟨5326100,0x228628e38e28a28628a18a2860860,[w27,w5,w1,w7,w2,w4,w6]⟩,
   ⟨5326100,0x228628e38a28a28628618a2860860,[w27,w3,w5,w1,w7,w2,w4,w6]⟩,
   ⟨9586980,0x228a28e38a28a28a28618a2860860,[w28,w3,w1,w7,w2,w4,w5]⟩,
   ⟨9586980,0x218a28a38e18a18a28a18a2820860,[w28,w6,w1,w7,w2,w4,w5]⟩,
   ⟨9586980,0x218a28a38a18a18a28618a2820860,[w28,w3,w6,w1,w7,w2,w4,w5]⟩,
   ⟨6391320,0x228a18e28e28a28a18a18a1860860,[w29,w4,w1,w7,w2,w3,w6]⟩,
   ⟨6391320,0x228628e38e28a28628a18a2860860,[w29,w5,w1,w7,w2,w3,w6]⟩,
   ⟨6391320,0x228618e28e28a28618a18a1860860,[w29,w4,w5,w1,w7,w2,w3,w6]⟩,
   ⟨10652200,0x228a18e28e28a28a18a18a1860860,[w30,w4,w1,w7,w2,w3,w5]⟩,
   ⟨10652200,0x218a28a38e18a18a28a18a2820860,[w30,w6,w1,w7,w2,w3,w5]⟩,
   ⟨10652200,0x218a18a28e18a18a18a18a1820860,[w30,w4,w6,w1,w7,w2,w3,w5]⟩,
   ⟨12782640,0x228628e38e28a28628a18a2860860,[w31,w5,w1,w7,w2,w3,w4]⟩,
   ⟨12782640,0x218a28a38e18a18a28a18a2820860,[w31,w6,w1,w7,w2,w3,w4]⟩,
   ⟨12782640,0x218628a38e18a18628a18a2820860,[w31,w5,w6,w1,w7,w2,w3,w4]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumB : ((listedRoots_67.drop 2).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesB := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validB : (((listedRoots_67.drop 2).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 1) = true := by
  rw [enumB]
  exact all_of_pieces statesB (fn_67 9 1) [7, 2, 9, 1, 3, 6, 7, 5, 4, 7] (by
      simp only [PieceProofs]
      repeat' apply And.intro
      all_goals decide +kernel)

def statesU : List St :=
  [⟨16244544,0x228a28e38e18628a28a18a2860860,[w32,w7,w2,w3,w4,w5,w6]⟩,
   ⟨16244544,0x228a28e38e08228a28a18a2860860,[w32,w1,w7,w2,w3,w4,w5,w6]⟩,
   ⟨15994749,0x228a28e38e28a28a28a18a2860860,[w33,w1,w2,w3,w4,w5,w6]⟩,
   ⟨15994749,0x228a28e38e28a28a28a18a2860860,[w33,w7,w1,w2,w3,w4,w5,w6]⟩,
   ⟨15179385,0x228a28e38a28a28a28618a2860860,[w34,w1,w7,w2,w4,w5,w6]⟩,
   ⟨15179385,0x228a28e38628a28a28218a2860860,[w34,w3,w1,w7,w2,w4,w5,w6]⟩,
   ⟨14114165,0x228a18e28e28a28a18a18a1860860,[w35,w1,w7,w2,w3,w5,w6]⟩,
   ⟨14114165,0x228a08e18e28a28a08a18a0860860,[w35,w4,w1,w7,w2,w3,w5,w6]⟩,
   ⟨11983725,0x228628e38e28a28628a18a2860860,[w36,w1,w7,w2,w3,w4,w6]⟩,
   ⟨11983725,0x228228e38e28a28228a18a2860860,[w36,w5,w1,w7,w2,w3,w4,w6]⟩,
   ⟨7722845,0x218a28a38e18a18a28a18a2820860,[w37,w1,w7,w2,w3,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumU : ((listedRoots_67.drop 2).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesU := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validU : (((listedRoots_67.drop 2).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 0) = true := by
  rw [enumU]
  exact all_of_pieces statesU (fn_67 9 0) [11] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma doneRoot : ((listedRoots_67.drop 2).take 1).all (fn_67 10 1) = true :=
  expand_refute 16244605 6640489 9604116 0xffffffffffffffffffffffff 0x20820820820820820820820820820 7 1 ((listedRoots_67.drop 2).take 1) (by decide +kernel) validB validU

end Branch67_2

namespace Branch67_4

def w0 : W := packedInput 3965 0xffffffffffff 0xf0f0f0f0f0f0f0f0f0f0f0f 0 0
def w1 : W := packedInput 61 16777215 0x30303030303030303030303 0x1040000000000000000 0
def w2 : W := packedInput 249856 0xffffff000000000000 0x303030303030303030303030 0 0
def w3 : W := packedInput 15990784 0xffffff000000000000000000 0xc0c0c0c0c0c0c0c0c0c0c0c0 0x1041000000000000001000001000 0
def w4 : W := packedInput 1065220 0xff0000ff00000000 0x414141414141414141414141 0x40000000040000000000 0
def w5 : W := packedInput 2130440 0xff00000000ff000000ff00 0x101010101010101010101010 0x1001000000001000001000000 0
def w6 : W := packedInput 4260880 0xff0000ff0000000000000000 0x60606060606060606060606 0x40000000000040000000000000 0
def w7 : W := packedInput 8521760 16711680 0xa8a8a8a8a8a8a8a8a8a8a8a8 0x1000040001001000000000040000 0
def w8 : W := packedInput 249917 0xffffff000000ffffff 0x333333333333333333333333 0 0
def w9 : W := packedInput 3904 0xffffff000000 0xc0c0c0c0c0c0c0c0c0c0c0c 0x41040000000000041000040 0
def w10 : W := packedInput 15990845 0xffffff000000000000ffffff 0xc3c3c3c3c3c3c3c3c3c3c3c3 0 0
def w11 : W := packedInput 4 0 0x10101010101010101010101 0x41040000040000000000 0
def w12 : W := packedInput 1065277 0xff0000ff00ffffff 0x434343434343434343434343 0 0
def w13 : W := packedInput 2130493 0xff00000000ff0000ffffff 0x131313131313131313131313 0 0
def w14 : W := packedInput 16 0 0x20202020202020202020202 0x40000001040040000000000000 0
def w15 : W := packedInput 4260925 0xff0000ff0000000000ffffff 0x70707070707070707070707 0 0
def w16 : W := packedInput 8521789 16777215 0xabababababababababababab 0x1000000000000000000 0
def w17 : W := packedInput 253760 0xffffffffffff000000 0x3c3c3c3c3c3c3c3c3c3c3c3c 0 0
def w18 : W := packedInput 1068868 0xff00ffffff000000 0x4d4d4d4d4d4d4d4d4d4d4d4d 0x40000000000000000000 0
def w19 : W := packedInput 2133832 0xff00000000ffffff00ff00 0x1c1c1c1c1c1c1c1c1c1c1c1c 0x1000000000000001000000 0
def w20 : W := packedInput 4263760 0xff0000ff0000ffffff000000 0xe0e0e0e0e0e0e0e0e0e0e0e 0 0
def w21 : W := packedInput 8523616 0xffffffff0000 0xacacacacacacacacacacacac 0x40000000000000000000000 0
def w22 : W := packedInput 16240640 0xffffffffffff000000000000 0xf0f0f0f0f0f0f0f0f0f0f0f0 0 0
def w23 : W := packedInput 16384 0xff00000000000000 0 0x40000000040000000000 0
def w24 : W := packedInput 1298692 0xffffff00ff00000000 0x717171717171717171717171 0 0
def w25 : W := packedInput 32768 0 0x101010101010101010101010 0x1001000000001000001000000 0
def w26 : W := packedInput 2347528 0xff00ffffffff000000ff00 0x303030303030303030303030 0 0
def w27 : W := packedInput 65536 0xff0000000000000000 0 0x40000000000040000000000000 0
def w28 : W := packedInput 4445200 0xff0000ffffff000000000000 0x363636363636363636363636 0 0
def w29 : W := packedInput 8640544 0xffffff000000ff0000 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w30 : W := packedInput 16007428 0xffffff00ff0000ff00000000 0xc1c1c1c1c1c1c1c1c1c1c1c1 0 0
def w31 : W := packedInput 16024072 0xffffff000000ff000000ff00 0xd0d0d0d0d0d0d0d0d0d0d0d0 0x1000000000000000000000000 0
def w32 : W := packedInput 16057360 0xffffffff0000000000000000 0xc6c6c6c6c6c6c6c6c6c6c6c6 0x40000000000000000000000000 0
def w33 : W := packedInput 16123936 0xffffff000000000000ff0000 0xe8e8e8e8e8e8e8e8e8e8e8e8 0x1000000000000000000000000000 0
def w34 : W := packedInput 3195660 0xff0000ff00ffff0000ff00 0x515151515151515151515151 0 0
def w35 : W := packedInput 5326100 0xff0000ffff0000ff00000000 0x474747474747474747474747 0 0
def w36 : W := packedInput 9586980 0xff0000ff00ff0000 0xe9e9e9e9e9e9e9e9e9e9e9e9 0 0
def w37 : W := packedInput 6391320 0xffff00ff0000ff000000ff00 0x161616161616161616161616 0 0
def w38 : W := packedInput 10652200 0xff00000000ff0000ffff00 0xb8b8b8b8b8b8b8b8b8b8b8b8 0 0
def w39 : W := packedInput 12782640 0xff0000ff0000000000ff0000 0xaeaeaeaeaeaeaeaeaeaeaeae 0 0
def w40 : W := packedInput 16244544 0xffffffffffffffffff000000 0xfcfcfcfcfcfcfcfcfcfcfcfc 0 0x1040000000000000000
def w41 : W := packedInput 15994749 0xffffff000000ffffffffffff 0xcfcfcfcfcfcfcfcfcfcfcfcf 0 0
def w42 : W := packedInput 15179385 0xffffffff00ffff00ffffffff 0xbebebebebebebebebebebebe 0 0x40000000040000000000
def w43 : W := packedInput 14114165 0xff00ffffffff00ffffff00ff 0xefefefefefefefefefefefef 0 0x1001000000001000001000000
def w44 : W := packedInput 11983725 0xffff00ffffffffffffffff 0xf9f9f9f9f9f9f9f9f9f9f9f9 0 0x40000000000040000000000000
def w45 : W := packedInput 7722845 0xffffffffffffffffff00ffff 0x575757575757575757575757 0 0x1000040001001000000000040000

def statesB : List St :=
  [⟨3965,0x228a28a28a18628a28a1861860820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩,
   ⟨249917,0x228a28a28a18628a28a1861860820,[w8,w1,w9,w3,w4,w5,w6,w7]⟩,
   ⟨249917,0x228a28a28a28a28a28a1861860820,[w8,w2,w9,w3,w4,w5,w6,w7]⟩,
   ⟨249917,0x228a28a28a18628a28a1861860820,[w8,w1,w2,w9,w3,w4,w5,w6,w7]⟩,
   ⟨15990845,0x228a28a28a18628a28a1861860820,[w10,w1,w9,w2,w4,w5,w6,w7]⟩,
   ⟨4,0x228a28a28218628a2821861860820,[w11,w4,w9,w2,w3,w5,w6,w7]⟩,
   ⟨4,0x228a28a28208228a2821861860820,[w11,w1,w4,w9,w2,w3,w5,w6,w7]⟩,
   ⟨1065277,0x228a28a28628a28a2861861860820,[w12,w4,w9,w2,w3,w5,w6,w7]⟩,
   ⟨1065277,0x228a28a28618628a2861861860820,[w12,w1,w4,w9,w2,w3,w5,w6,w7]⟩,
   ⟨2130493,0x228a28a28a28a28a28a1861860820,[w13,w9,w2,w3,w4,w6,w7]⟩,
   ⟨2130493,0x228a28a28a18628a28a1861860820,[w13,w1,w9,w2,w3,w4,w6,w7]⟩,
   ⟨2130493,0x228a18a18a28a28a18a1860860820,[w13,w5,w9,w2,w3,w4,w6,w7]⟩,
   ⟨2130493,0x228a18a18a18628a18a1860860820,[w13,w1,w5,w9,w2,w3,w4,w6,w7]⟩,
   ⟨16,0x228228a28a18628228a1861860820,[w14,w6,w9,w2,w3,w4,w5,w7]⟩,
   ⟨16,0x228228a28a08228228a1861860820,[w14,w1,w6,w9,w2,w3,w4,w5,w7]⟩,
   ⟨4260925,0x228628a28a28a28628a1861860820,[w15,w6,w9,w2,w3,w4,w5,w7]⟩,
   ⟨4260925,0x228628a28a18628628a1861860820,[w15,w1,w6,w9,w2,w3,w4,w5,w7]⟩,
   ⟨8521789,0x228a28a28a28a28a28a1861860820,[w16,w9,w2,w3,w4,w5,w6]⟩,
   ⟨8521789,0x228a28a28a18628a28a1861860820,[w16,w1,w9,w2,w3,w4,w5,w6]⟩,
   ⟨8521789,0x218a28628a18a18a28a1861820820,[w16,w7,w9,w2,w3,w4,w5,w6]⟩,
   ⟨8521789,0x218a28628a08618a28a1861820820,[w16,w1,w7,w9,w2,w3,w4,w5,w6]⟩,
   ⟨253760,0x228a28a28a28a28a28a1861860820,[w17,w2,w1,w3,w4,w5,w6,w7]⟩,
   ⟨1068868,0x228a28a28a28a28a28a1861860820,[w18,w1,w2,w3,w5,w6,w7]⟩,
   ⟨1068868,0x228a28a28628a28a2861861860820,[w18,w4,w1,w2,w3,w5,w6,w7]⟩,
   ⟨2133832,0x228a28a28a28a28a28a1861860820,[w19,w1,w2,w3,w4,w6,w7]⟩,
   ⟨2133832,0x228a18a18a28a28a18a1860860820,[w19,w5,w1,w2,w3,w4,w6,w7]⟩,
   ⟨4263760,0x228628a28a28a28628a1861860820,[w20,w6,w1,w2,w3,w4,w5,w7]⟩,
   ⟨8523616,0x218a28628a18a18a28a1861820820,[w21,w7,w1,w2,w3,w4,w5,w6]⟩,
   ⟨16240640,0x228a28a28a28a28a28a1861860820,[w22,w2,w1,w9,w4,w5,w6,w7]⟩,
   ⟨16384,0x228a28a28228a28a2821861860820,[w23,w4,w1,w9,w3,w5,w6,w7]⟩,
   ⟨16384,0x228a28a28228a28a2821861860820,[w23,w2,w4,w1,w9,w3,w5,w6,w7]⟩,
   ⟨1298692,0x228a28a28a28a28a28a1861860820,[w24,w1,w9,w3,w5,w6,w7]⟩,
   ⟨1298692,0x228a28a28a28a28a28a1861860820,[w24,w2,w1,w9,w3,w5,w6,w7]⟩,
   ⟨1298692,0x228a28a28628a28a2861861860820,[w24,w4,w1,w9,w3,w5,w6,w7]⟩,
   ⟨1298692,0x228a28a28628a28a2861861860820,[w24,w2,w4,w1,w9,w3,w5,w6,w7]⟩,
   ⟨32768,0x228a18a18a28a28a18a1860860820,[w25,w1,w9,w3,w4,w6,w7]⟩,
   ⟨32768,0x228a18a18a28a28a18a1860860820,[w25,w2,w1,w9,w3,w4,w6,w7]⟩,
   ⟨2347528,0x228a18a18a28a28a18a1860860820,[w26,w5,w1,w9,w3,w4,w6,w7]⟩,
   ⟨2347528,0x228a18a18a28a28a18a1860860820,[w26,w2,w5,w1,w9,w3,w4,w6,w7]⟩,
   ⟨65536,0x228228a28a28a28228a1861860820,[w27,w6,w1,w9,w3,w4,w5,w7]⟩,
   ⟨65536,0x228228a28a28a28228a1861860820,[w27,w2,w6,w1,w9,w3,w4,w5,w7]⟩,
   ⟨4445200,0x228a28a28a28a28a28a1861860820,[w28,w1,w9,w3,w4,w5,w7]⟩,
   ⟨4445200,0x228a28a28a28a28a28a1861860820,[w28,w2,w1,w9,w3,w4,w5,w7]⟩,
   ⟨4445200,0x228628a28a28a28628a1861860820,[w28,w6,w1,w9,w3,w4,w5,w7]⟩,
   ⟨4445200,0x228628a28a28a28628a1861860820,[w28,w2,w6,w1,w9,w3,w4,w5,w7]⟩,
   ⟨8640544,0x218a28628a18a18a28a1861820820,[w29,w7,w1,w9,w3,w4,w5,w6]⟩,
   ⟨8640544,0x218a28628a18a18a28a1861820820,[w29,w2,w7,w1,w9,w3,w4,w5,w6]⟩,
   ⟨16007428,0x228a28a28628a28a2861861860820,[w30,w4,w1,w9,w2,w5,w6,w7]⟩,
   ⟨16024072,0x228a28a28a28a28a28a1861860820,[w31,w1,w9,w2,w4,w6,w7]⟩,
   ⟨16024072,0x228a18a18a28a28a18a1860860820,[w31,w5,w1,w9,w2,w4,w6,w7]⟩,
   ⟨16057360,0x228a28a28a28a28a28a1861860820,[w32,w1,w9,w2,w4,w5,w7]⟩,
   ⟨16057360,0x228628a28a28a28628a1861860820,[w32,w6,w1,w9,w2,w4,w5,w7]⟩,
   ⟨16123936,0x218a28628a18a18a28a1861820820,[w33,w7,w1,w9,w2,w4,w5,w6]⟩,
   ⟨3195660,0x228a28a28628a28a2861861860820,[w34,w4,w1,w9,w2,w3,w6,w7]⟩,
   ⟨3195660,0x228a18a18a28a28a18a1860860820,[w34,w5,w1,w9,w2,w3,w6,w7]⟩,
   ⟨3195660,0x228a18a18628a28a1861860860820,[w34,w4,w5,w1,w9,w2,w3,w6,w7]⟩,
   ⟨5326100,0x228a28a28628a28a2861861860820,[w35,w4,w1,w9,w2,w3,w5,w7]⟩,
   ⟨5326100,0x228628a28a28a28628a1861860820,[w35,w6,w1,w9,w2,w3,w5,w7]⟩,
   ⟨5326100,0x228628a28628a2862861861860820,[w35,w4,w6,w1,w9,w2,w3,w5,w7]⟩,
   ⟨9586980,0x228a28a28628a28a2861861860820,[w36,w4,w1,w9,w2,w3,w5,w6]⟩,
   ⟨9586980,0x218a28628a18a18a28a1861820820,[w36,w7,w1,w9,w2,w3,w5,w6]⟩,
   ⟨9586980,0x218a28628618a18a2861861820820,[w36,w4,w7,w1,w9,w2,w3,w5,w6]⟩,
   ⟨6391320,0x228a18a18a28a28a18a1860860820,[w37,w5,w1,w9,w2,w3,w4,w7]⟩,
   ⟨6391320,0x228628a28a28a28628a1861860820,[w37,w6,w1,w9,w2,w3,w4,w7]⟩,
   ⟨6391320,0x228618a18a28a28618a1860860820,[w37,w5,w6,w1,w9,w2,w3,w4,w7]⟩,
   ⟨10652200,0x228a18a18a28a28a18a1860860820,[w38,w5,w1,w9,w2,w3,w4,w6]⟩,
   ⟨10652200,0x218a28628a18a18a28a1861820820,[w38,w7,w1,w9,w2,w3,w4,w6]⟩,
   ⟨10652200,0x218a18618a18a18a18a1860820820,[w38,w5,w7,w1,w9,w2,w3,w4,w6]⟩,
   ⟨12782640,0x228628a28a28a28628a1861860820,[w39,w6,w1,w9,w2,w3,w4,w5]⟩,
   ⟨12782640,0x218a28628a18a18a28a1861820820,[w39,w7,w1,w9,w2,w3,w4,w5]⟩,
   ⟨12782640,0x218628628a18a18628a1861820820,[w39,w6,w7,w1,w9,w2,w3,w4,w5]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumB : ((listedRoots_67.drop 4).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesB := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validB : (((listedRoots_67.drop 4).take 1).flatMap (kidsLB 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 1) = true := by
  rw [enumB]
  exact all_of_pieces statesB (fn_67 9 1) [6, 3, 1, 4, 3, 2, 3, 1, 1, 6, 1, 1, 1, 2, 1, 1, 5, 6, 17, 6] (by
      simp only [PieceProofs]
      repeat' apply And.intro
      all_goals decide +kernel)

def statesU : List St :=
  [⟨16244544,0x228a28a28a18628a28a1861860820,[w40,w9,w2,w3,w4,w5,w6,w7]⟩,
   ⟨16244544,0x228a28a28a08228a28a1861860820,[w40,w1,w9,w2,w3,w4,w5,w6,w7]⟩,
   ⟨15994749,0x228a28a28a28a28a28a1861860820,[w41,w1,w9,w3,w4,w5,w6,w7]⟩,
   ⟨15994749,0x228a28a28a28a28a28a1861860820,[w41,w2,w1,w9,w3,w4,w5,w6,w7]⟩,
   ⟨15179385,0x228a28a28628a28a2861861860820,[w42,w1,w9,w2,w3,w5,w6,w7]⟩,
   ⟨15179385,0x228a28a28228a28a2821861860820,[w42,w4,w1,w9,w2,w3,w5,w6,w7]⟩,
   ⟨14114165,0x228a18a18a28a28a18a1860860820,[w43,w1,w9,w2,w3,w4,w6,w7]⟩,
   ⟨11983725,0x228628a28a28a28628a1861860820,[w44,w1,w9,w2,w3,w4,w5,w7]⟩,
   ⟨11983725,0x228228a28a28a28228a1861860820,[w44,w6,w1,w9,w2,w3,w4,w5,w7]⟩,
   ⟨7722845,0x218a28628a18a18a28a1861820820,[w45,w1,w9,w2,w3,w4,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumU : ((listedRoots_67.drop 4).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9) = statesU := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validU : (((listedRoots_67.drop 4).take 1).flatMap (kidsLU 16244605 0xffffffffffffffffffffffff 0x20820820820820820820820820820 9)).all (fn_67 9 0) = true := by
  rw [enumU]
  exact all_of_pieces statesU (fn_67 9 0) [10] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma doneRoot : ((listedRoots_67.drop 4).take 1).all (fn_67 10 1) = true :=
  expand_refute 16244605 6640489 9604116 0xffffffffffffffffffffffff 0x20820820820820820820820820820 7 1 ((listedRoots_67.drop 4).take 1) (by decide +kernel) validB validU

end Branch67_4

def lanes_68 : List (ℕ × ℕ) := [(0xf3cf3c, 10), (0xbaebae, 9), (0xdb6db6, 9), (0x38e38e, 7), (0x79e780, 7), (0x38e380, 6), (0x3cf3c, 8), (0xf3c03c, 8), (0xe38e38, 7), (0xd34d34, 7), (0xb2cb2c, 7), (0x71c71c, 7), (0xf3cf00, 7), (0x71c700, 6), (0x34d34, 6), (0x2cb2c, 6), (0x1c71c, 6), (0xe38038, 6), (0xd34034, 6), (0x71c01c, 6)]
def inpw_68 : List W :=
  [packedInput 62 4194303 0x700e01c0380700e01c03807 0x41000000000041000000 0,
   packedInput 3968 0xfffffc00000 0x380700e01c0380700e01c038 0x41040000000000000040000000000 0,
   packedInput 253952 0x3fffff00000000000 0x1c0380700e01c0380700e01c0 0 0,
   packedInput 16252928 0x7fffffffc0000000000000000 0x600c0180300600c0180300600 0x1041000000000001000000000 0,
   packedInput 532610 0x1ffc0000000000000000 0x490921242484909212424849 0x41041041041041041041000000001 0,
   packedInput 1065220 0x7ff001ffc00000 0x2024048090120240480901202 0x40000000000001000000000000 0,
   packedInput 2130440 0xffe00000000ffe000007ff 0x801002004008010020040080 0x1000001000000040000000001000 0,
   packedInput 4260880 0x7ff000003ff80000000000000 0x140280500a0140280500a014 0x40000001000000040040040 0,
   packedInput 8521760 4192256 0x520a4148290520a4148290520 0x40001000040040000000041040000 0]
abbrev fn_68 (k nu : ℕ) (s : St) : Bool := !noptF 16510910 6898472 9612438 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_68 : List St := ((enumerateSublists inpw_68).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 0x9249249249238e38e38a29238e1860 10)).map (fun l => ⟨0, Nat.sub 0x9249249249238e38e38a29238e1860 (sumC l), l⟩)
abbrev listedRoots_68 : List St := rootsFromMasks inpw_68 0x9249249249238e38e38a29238e1860 [487, 491, 493, 494, 495]

def lanes_69 : List (ℕ × ℕ) := [(0x1e79e780, 9), (0x1e01e79e, 8), (0x1c71c71c, 8), (0x1c71c01c, 7), (0x1c01c71c, 7), (0x71c71c, 7), (0x71c01c, 6), (0x1c71c, 6), (0xe38e00e, 7), (0x38e38e, 7), (0x1e780780, 7), (0x79e780, 7), (0x16580580, 6), (0x71c700, 6), (0xe38e000, 6), (0x38e380, 6)]
def inpw_69 : List W := mkInpw 511305630 476660488 lanes_69
abbrev fn_69 (k nu : ℕ) (s : St) : Bool := !noptF 511305630 476660488 34645142 0x7ffffffffffffffffffffffff 0x820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_69 : List St := ((enumerateSublists inpw_69).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820 0x8e38e38a28a28e38a28a1860 9)).map (fun l => ⟨0, Nat.sub 0x8e38e38a28a28e38a28a1860 (sumC l), l⟩)
abbrev listedRoots_69 : List St := rootsFromMasks inpw_69 0x8e38e38a28a28e38a28a1860 [254, 382, 446, 478, 510]

def lanes_70 : List (ℕ × ℕ) := [(0x2ebae02e, 9), (0xbaebae, 9), (0x2cb2c02c, 7), (0xb2cb2c, 7), (0x2c02c02c, 6), (0x2cb2c, 6), (0xe38e00e, 7), (0x38e38e, 7), (0xe38e000, 6), (0x38e380, 6), (0x2eb8002e, 6), (0x26980026, 5)]
def inpw_70 : List W :=
  [packedInput 46 4194303 0x300600c0180300600c01803 0x41000000000000 0,
   packedInput 2944 0xfffffc00000 0xc0180300600c0180300600c 0x41001001001001001 0,
   packedInput 188416 0x7ff00000000000 0x700e01c0380700e01c038070 0x41000000000000000 0,
   packedInput 12058624 0x1fffff80000000000000 0x180300600c0180300600c0180 1090519040 0,
   packedInput 771751936 0x7ffffe0000000000000000000 0x600c0180300600c0180300600 0x40040040040040 0,
   packedInput 34087042 0x3ff80000000000000 0x21542a8550aa1542a8550aa15 1090785280 0,
   packedInput 68174084 0xffe000007ff001ffc00000 0x821042084108210420841082 0 0,
   packedInput 136348168 0x7ff001ffc00000ffe000007ff 0x200400801002004008010020 0x40000000000000000 0,
   packedInput 545392672 4192256 0x548a91522a4548a91522a4548 0x41041000000000 0]
abbrev fn_70 (k nu : ℕ) (s : St) : Bool := !noptF 784001966 203965224 580036742 0x7ffffffffffffffffffffffff 0x820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_70 : List St := ((enumerateSublists inpw_70).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820 0x9238e38a28e38a2820 9)).map (fun l => ⟨0, Nat.sub 0x9238e38a28e38a2820 (sumC l), l⟩)
abbrev listedRoots_70 : List St := rootsFromMasks inpw_70 0x9238e38a28e38a2820 [237, 365, 429, 461, 493]

def lanes_71 : List (ℕ × ℕ) := [(0xf3cf3c, 10), (0x3c03cf3c, 9), (0x3cf3c03c, 9), (0x1c71c71c, 8), (0x34d34d34, 8), (0x3cf00f3c, 8), (0x3cf0003c, 7), (0x3c03c03c, 7), (0x3c000f3c, 7), (0xf3c03c, 8), (0x3cf3c, 8), (0x1c71c01c, 7), (0x1c01c71c, 7), (0x34d00d34, 7), (0x34d00034, 6), (0x34000d34, 6), (0x2cb2c02c, 7), (0x2c02c02c, 6), (0xf3cf00, 7), (0x71c71c, 7), (0x71c700, 6), (0x71c01c, 6), (0x1c71c, 6), (0xd34d34, 7)]
def inpw_71 : List W :=
  [packedInput 60 262143 0xc06030180c06030180c0603 0x1001000000000000000000000000000 0,
   packedInput 3840 68719214592 0x30180c06030180c06030180c 0x40000041001000040040041000001000 0,
   packedInput 245760 0x3ffff000000000 0xc06030180c06030180c06030 0x41040000001001040000000 0,
   packedInput 15728640 0xffffc0000000000000 0x30180c06030180c06030180c0 0x1000000040040001001001040000000040 0,
   packedInput 1006632960 0x7ffffff000000000000000000 0x4020100804020100804020100 0x41041041000000000001040000000000001 0,
   packedInput 68174084 0x1ff0000001ff007fc0000 0x1048241209048241209048241 0 0,
   packedInput 136348168 0x3fe00007fc0000ff80001ff 0x402010080402010080402010 0x40000000000041040000000000001000000 0,
   packedInput 272696336 0x7fc0000ff803fe00000000000 0x180c06030180c06030180c06 0x41000000000000000000000000 0,
   packedInput 545392672 261632 0x6a351a8d46a351a8d46a351a8 0x1041040000000001040000000000040000 0]
abbrev fn_71 (k nu : ℕ) (s : St) : Bool := !noptF 1022611260 476136232 546475028 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_71 : List St := ((enumerateSublists inpw_71).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8e49248e39239248e38e28a38e38a28a1860 10)).map (fun l => ⟨0, Nat.sub 0x8e49248e39239248e38e28a38e38a28a1860 (sumC l), l⟩)
abbrev listedRoots_71 : List St := rootsFromMasks inpw_71 0x8e49248e39239248e38e28a38e38a28a1860 [239, 367, 431, 463, 495]

def lanes_72 : List (ℕ × ℕ) := [(0x3df7d, 9), (0x3c03cf3c, 9), (0x3c03c03c, 7), (0x3c000f3c, 7), (0x3cf3c, 8), (0x1c01c71c, 7), (0x2c02c02c, 6), (0x34000d34, 6), (0x1c71c, 6), (0x2cb2c, 6), (0x34d34, 6)]
def inpw_72 : List W :=
  [packedInput 61 2097151 0x3060c183060c183060c183 0 0,
   packedInput 3904 4398044413952 0xc183060c183060c183060c 68719480832 0,
   packedInput 249856 0x7ffffc0000000000 0x3060c183060c183060c1830 4398046773248 0,
   packedInput 1023410176 0x7ffffff8000000000000000 0x40810204081020408102040 0x1041000001000001 0,
   packedInput 16781377 0x3f8001fc000fe0007f 0 0x1041041041041040 0,
   packedInput 67125508 0x1fc000fe0007f0000000 0x1020408102040810204081 0 0,
   packedInput 134251016 0xfe000000003f800003f80 0x10204081020408102040810 0x1000040000000000 0,
   packedInput 268502032 0x7f000007f00000000000000 0x60c183060c183060c18306 0x40001000000000 0,
   packedInput 537004064 2080768 0x68d1a3468d1a3468d1a3468 0x1000040000000 0]
abbrev fn_72 (k nu : ℕ) (s : St) : Bool := !noptF 1023663997 486626153 537037844 0x7ffffffffffffffffffffff 0x20820820820820820 k nu s.ls s.pz s.ws
abbrev rs_72 : List St := ((enumerateSublists inpw_72).filter (okRoot 0x7ffffffffffffffffffffff 0x20820820820820820 0x238e38e38a18a2820 9)).map (fun l => ⟨0, Nat.sub 0x238e38e38a18a2820 (sumC l), l⟩)
abbrev listedRoots_72 : List St := rootsFromMasks inpw_72 0x238e38e38a18a2820 [487]

def lanes_73 : List (ℕ × ℕ) := [(0x3c03cf3c, 9), (0x3e03e03e, 8), (0x1e01e79e, 8), (0x3cf3c, 8), (0x1c01c71c, 7), (0x3c000f3c, 7), (0x34000d34, 6), (0x34d34, 6), (0x2cb2c, 6), (0x1c71c, 6), (0x3c03c03c, 7), (0x2c02c02c, 6)]
def inpw_73 : List W :=
  [packedInput 62 4194303 0x700e01c0380700e01c03807 0 0,
   packedInput 3968 0xfffffc00000 0x380700e01c0380700e01c038 0x41000000000000040 0,
   packedInput 253952 0x3fffff00000000000 0x1c0380700e01c0380700e01c0 69793218560 0,
   packedInput 1040187392 0x7fffffffc0000000000000000 0x600c0180300600c0180300600 0x41040000040000 0,
   packedInput 33562754 0 0x24949292524a4949292524a49 0x41041041041040001 0,
   packedInput 67125508 0x1ffc007ff001ffc00000 0x20040080100200400801002 0 0,
   packedInput 134251016 0xffe00000000ffe000007ff 0x801002004008010020040080 4466765987840 0,
   packedInput 268502032 0x7ff000003ff80000000000000 0x140280500a0140280500a014 0x40001000000000000 0,
   packedInput 537004064 4192256 0x520a4148290520a4148290520 0x40000001001000 0]
abbrev fn_73 (k nu : ℕ) (s : St) : Bool := !noptF 1040445374 469844776 570600598 0x7ffffffffffffffffffffffff 0x820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_73 : List St := ((enumerateSublists inpw_73).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820 0x8e28e38e38a2861860 9)).map (fun l => ⟨0, Nat.sub 0x8e28e38e38a2861860 (sumC l), l⟩)
abbrev listedRoots_73 : List St := rootsFromMasks inpw_73 0x8e28e38e38a2861860 [487, 491, 493, 494, 495]

def lanes_74 : List (ℕ × ℕ) := [(0x36d80db6, 9)]
def inpw_74 : List W := mkInpw 1056444350 476578600 lanes_74
abbrev fn_74 (k nu : ℕ) (s : St) : Bool := !noptF 1056444350 476578600 579865750 0xfffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_74 : List St := ((enumerateSublists inpw_74).filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_74 : List St := rootsFromMasks inpw_74 32 [439, 443, 445, 446, 447]

def lanes_75 : List (ℕ × ℕ) := [(0x3cf3c03c, 9)]
def inpw_75 : List W := mkInpw 1056694334 476659752 lanes_75
abbrev fn_75 (k nu : ℕ) (s : St) : Bool := !noptF 1056694334 476659752 580034582 0xfffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_75 : List St := ((enumerateSublists inpw_75).filter (okRoot 0xfffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_75 : List St := rootsFromMasks inpw_75 32 [487, 491, 493, 494, 495]

def lanes_76 : List (ℕ × ℕ) := [(0x1e79e780, 9), (0x79e780780, 8), (0x78079e780, 8), (0x1e780780, 7), (0x79e780, 7), (0xe38e000, 6), (0x38e380, 6), (0x16580580, 6), (0x71c700, 6)]
def inpw_76 : List W :=
  [packedInput 1920 1048575 0xc0300c0300c0300c0300c03 1073741824 0,
   packedInput 122880 1099510579200 0x300c0300c0300c0300c0300c 4398046773312 0,
   packedInput 7864320 0x3fffffff0000000000 0x401004010040100401004010 0 0,
   packedInput 503316480 0xfffffffc00000000000000000 0x802008020080200802008020 0x1001001001000 0,
   packedInput 32212254720 0 0xf03c0f03c0f03c0f03c0f03c0 0x1041041040001 0,
   packedInput 2181570688 0x3ff0000000000 0x1946519465194651946519465 0x1000000000000 0,
   packedInput 4363141376 0xffc0000000003ff003ff 0x2409024090240902409024090 0 0,
   packedInput 8726282752 0x3ff00000ffc0000000ffc00 0x4210842108421084210842108 4398046511104 0,
   packedInput 17452565504 0xffc00003ff00000ffc0000000 0x80a0280a0280a0280a0280a02 69793218560 0]
abbrev fn_76 (k nu : ℕ) (s : St) : Bool := !noptF 32723560320 476660480 32246899840 0xfffffffffffffffffffffffff 0x20820820820820 k nu s.ls s.pz s.ws
abbrev rs_76 : List St := ((enumerateSublists inpw_76).filter (okRoot 0xfffffffffffffffffffffffff 0x20820820820820 0x238e38e28a1860 9)).map (fun l => ⟨0, Nat.sub 0x238e38e28a1860 (sumC l), l⟩)
abbrev listedRoots_76 : List St := rootsFromMasks inpw_76 0x238e38e28a1860 [239, 367, 431, 463, 495]

def lanes_77 : List (ℕ × ℕ) := [(0x2ebae02e, 9), (0xb2cb2c02c, 8), (0x38e38e00e, 8), (0xbaeb8002e, 8), (0xe38e00e, 7), (0xe38e000, 6), (0x2cb2c02c, 7), (0x2c02c02c, 6), (0x2eb8002e, 6), (0x26980026, 5)]
def inpw_77 : List W :=
  [packedInput 46 67108863 0xc006003001800c006003 1073741824 0,
   packedInput 188416 549688705024 0x7003801c00e007003801c 0x41000000040000 0,
   packedInput 12058624 0x1ffffff8000000000 0x1800c006003001800c0060 4398046511104 0,
   packedInput 771751936 0x7fffffe0000000000000000 0x6003001800c00600300180 0 0,
   packedInput 49392123904 0 0x7803c01e00f007803c01e00 0x41041041000001 0,
   packedInput 2181570562 0xfff8000000000 0xa1450a2851428a1450a285 4466765987904 0,
   packedInput 4363141124 0x3ffe0000007ffc000000 0x10888444222111088844422 0 0,
   packedInput 8726282248 0x7ffc001fff0000000001fff 0x20210108084042021010808 0x40000000000000 0,
   packedInput 34905128992 67100672 0x45422a11508a845422a1150 1090523136 0]
abbrev fn_77 (k nu : ℕ) (s : St) : Bool := !noptF 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 k nu s.ls s.pz s.ws
abbrev rs_77 : List St := ((enumerateSublists inpw_77).filter (okRoot 0x7ffffffffffffffffffffff 0x820820820820820 0x9238e28e2861860 9)).map (fun l => ⟨0, Nat.sub 0x9238e28e2861860 (sumC l), l⟩)
abbrev listedRoots_77 : List St := rootsFromMasks inpw_77 0x9238e28e2861860 [239, 367, 431, 463, 495]

namespace Branch77_4

def w0 : W := packedInput 12058670 0x1ffffff8003ffffff 0x18c0c6063031818c0c6063 0 0
def w1 : W := packedInput 46 67108863 0xc006003001800c006003 1073741824 0
def w2 : W := packedInput 12058624 0x1ffffff8000000000 0x1800c006003001800c0060 4398046511104 0
def w3 : W := packedInput 188416 549688705024 0x7003801c00e007003801c 0x41000000040000 0
def w4 : W := packedInput 771751936 0x7fffffe0000000000000000 0x6003001800c00600300180 0 0
def w5 : W := packedInput 2181570562 0xfff8000000000 0xa1450a2851428a1450a285 4466765987904 0
def w6 : W := packedInput 4363141124 0x3ffe0000007ffc000000 0x10888444222111088844422 0 0
def w7 : W := packedInput 8726282248 0x7ffc001fff0000000001fff 0x20210108084042021010808 0x40000000000000 0
def w8 : W := packedInput 34905128992 67100672 0x45422a11508a845422a1150 1090523136 0
def w9 : W := packedInput 771751982 0x7fffffe0000000003ffffff 0x60c3061830c1860c306183 0 0
def w10 : W := packedInput 2181570606 0xfff8003ffffff 0xa1c50e2871438a1c50e287 0 0
def w11 : W := packedInput 4363141166 0x3ffe0000007fffffffff 0x108c846423211908c846423 0 0
def w12 : W := packedInput 8726282286 0x7ffc001fff0000003ffffff 0x202d01680b405a02d01680b 0 0
def w13 : W := packedInput 34905129006 67108863 0x454e2a71538a9c54e2a7153 1073741824 0
def w14 : W := packedInput 771940352 0x7fffffe0000007ffc000000 0x67033819c0ce067033819c 0 0
def w15 : W := packedInput 2181750786 0xffffffc000000 0xa7453a29d14e8a7453a29d 0 0
def w16 : W := packedInput 8726437896 0x7ffc001fff0007ffc001fff 0x207103881c40e207103881c 0x40000000000000 0
def w17 : W := packedInput 34905186336 549755805696 0x45722b915c8ae45722b915c 0 0
def w18 : W := packedInput 783810560 0x7ffffffffffff8000000000 0x7803c01e00f007803c01e0 0 0
def w19 : W := packedInput 2193104898 0x1ffffff8000000000 0xb945ca2e51728b945ca2e5 4398046511104 0
def w20 : W := packedInput 4374151172 0x3ffffffffffffc000000 0x11888c446223111888c4462 0 0
def w21 : W := packedInput 8736243720 0x7ffc001ffffff8000001fff 0x21a10d086843421a10d0868 0 0
def w22 : W := packedInput 34908799008 0x1ffffff8003ffe000 0x45c22e11708b845c22e1170 0 0
def w23 : W := packedInput 2919768066 0x7fffffe000fff8000000000 0xe1470a3851c28e1470a385 0 0
def w24 : W := packedInput 67108864 0x3ffe0000000000000000 0 0 0
def w25 : W := packedInput 5067784196 0x7fffffe0000007ffc000000 0x1688b445a22d11688b445a2 0 0
def w26 : W := packedInput 134217728 0x7ffc0000000000000000000 0 0x40000000000000 0
def w27 : W := packedInput 9363816456 0x7fffffffff0000000001fff 0x26213109884c42621310988 0 0
def w28 : W := packedInput 35140010016 0x7fffffe0000000003ffe000 0x47423a11d08e847423a11d0 0 0
def w29 : W := packedInput 10907852810 0x7ffc001ffffff8000001fff 0x2a3551aa8d546aa3551aa8d 0 0
def w30 : W := packedInput 13089423372 0x7fffffffff0007ffc001fff 0x30a9854c2a61530a9854c2a 0 0
def w31 : W := packedInput 43631411240 0x7ffc001fff0000003ffffff 0x65632b1958cac65632b1958 0 0
def w32 : W := packedInput 50176122880 0x7fffffffffffffffc000000 0x7ff3ff9ffcffe7ff3ff9ffc 0 1073741824
def w33 : W := packedInput 50164064302 0x7fffffe0000007fffffffff 0x7e7ff3ff9ffcffe7ff3ff9f 0 4398046511104
def w34 : W := packedInput 49404370990 0x1ffffffffffffffff 0x79ffcffe7ff3ff9ffcffe7f 0 0
def w35 : W := packedInput 45812981802 0x7ffc001ffffff8003ffffff 0x6f777bbbdddeeef777bbbdd 0 0
def w36 : W := packedInput 41449840678 0x3ffe000fffffffffe000 0x5fdefef7f7bfbdfdefef7f7 0 0x40000000000000

def statesB : List St :=
  [⟨12058670,0x8a2821821820820,[w0,w1,w2,w3,w4,w5,w6,w7,w8]⟩,
   ⟨771751982,0x8a2861821820820,[w9,w1,w4,w3,w2,w5,w6,w7,w8]⟩,
   ⟨2181570606,0x8a2861861820820,[w10,w3,w2,w4,w6,w7,w8]⟩,
   ⟨2181570606,0x8a2861821820820,[w10,w1,w3,w2,w4,w6,w7,w8]⟩,
   ⟨4363141166,0x8a2861861820820,[w11,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861821820820,[w11,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861861820820,[w11,w6,w3,w2,w4,w5,w7,w8]⟩,
   ⟨4363141166,0x8a2861821820820,[w11,w1,w6,w3,w2,w4,w5,w7,w8]⟩,
   ⟨8726282286,0x8a2861821820820,[w12,w1,w3,w2,w4,w5,w6,w8]⟩,
   ⟨8726282286,0x862861821820820,[w12,w1,w7,w3,w2,w4,w5,w6,w8]⟩,
   ⟨34905129006,0x8a2861821820820,[w13,w1,w3,w2,w4,w5,w6,w7]⟩,
   ⟨771940352,0x8a2861861820820,[w14,w4,w1,w2,w5,w6,w7,w8]⟩,
   ⟨2181750786,0x8a2861861820820,[w15,w1,w2,w4,w6,w7,w8]⟩,
   ⟨8726437896,0x8a2861861820820,[w16,w1,w2,w4,w5,w6,w8]⟩,
   ⟨8726437896,0x862861861820820,[w16,w7,w1,w2,w4,w5,w6,w8]⟩,
   ⟨34905186336,0x8a2861861820820,[w17,w1,w2,w4,w5,w6,w7]⟩,
   ⟨783810560,0x8a2821861820820,[w18,w2,w4,w1,w3,w5,w6,w7,w8]⟩,
   ⟨2193104898,0x8a2821861820820,[w19,w2,w1,w3,w4,w6,w7,w8]⟩,
   ⟨4374151172,0x8a2861861820820,[w20,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2821861820820,[w20,w2,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2861861820820,[w20,w6,w1,w3,w4,w5,w7,w8]⟩,
   ⟨4374151172,0x8a2821861820820,[w20,w2,w6,w1,w3,w4,w5,w7,w8]⟩,
   ⟨8736243720,0x8a2821861820820,[w21,w2,w1,w3,w4,w5,w6,w8]⟩,
   ⟨8736243720,0x862821861820820,[w21,w2,w7,w1,w3,w4,w5,w6,w8]⟩,
   ⟨34908799008,0x8a2861861820820,[w22,w1,w3,w4,w5,w6,w7]⟩,
   ⟨34908799008,0x8a2821861820820,[w22,w2,w1,w3,w4,w5,w6,w7]⟩,
   ⟨2919768066,0x8a2861861820820,[w23,w1,w3,w2,w6,w7,w8]⟩,
   ⟨2919768066,0x8a2861861820820,[w23,w4,w1,w3,w2,w6,w7,w8]⟩,
   ⟨67108864,0x8a2861861820820,[w24,w4,w6,w1,w3,w2,w5,w7,w8]⟩,
   ⟨5067784196,0x8a2861861820820,[w25,w4,w1,w3,w2,w5,w7,w8]⟩,
   ⟨5067784196,0x8a2861861820820,[w25,w4,w6,w1,w3,w2,w5,w7,w8]⟩,
   ⟨134217728,0x822861861820820,[w26,w4,w7,w1,w3,w2,w5,w6,w8]⟩,
   ⟨9363816456,0x8a2861861820820,[w27,w4,w1,w3,w2,w5,w6,w8]⟩,
   ⟨9363816456,0x862861861820820,[w27,w4,w7,w1,w3,w2,w5,w6,w8]⟩,
   ⟨35140010016,0x8a2861861820820,[w28,w1,w3,w2,w5,w6,w7]⟩,
   ⟨35140010016,0x8a2861861820820,[w28,w4,w1,w3,w2,w5,w6,w7]⟩,
   ⟨10907852810,0x862861861820820,[w29,w7,w1,w3,w2,w4,w6,w8]⟩,
   ⟨13089423372,0x862861861820820,[w30,w6,w7,w1,w3,w2,w4,w5,w8]⟩,
   ⟨43631411240,0x862861861820820,[w31,w7,w1,w3,w2,w4,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumB : ((listedRoots_77.drop 4).take 1).flatMap (kidsLB 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8) = statesB := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validB : (((listedRoots_77.drop 4).take 1).flatMap (kidsLB 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8)).all (fn_77 8 1) = true := by
  rw [enumB]
  exact all_of_pieces statesB (fn_77 8 1) [3, 1, 1, 6, 1, 1, 2, 4, 7, 1, 1, 3, 3, 5] (by
      simp only [PieceProofs]
      repeat' apply And.intro
      all_goals decide +kernel)

def statesU : List St :=
  [⟨50176122880,0x8a2861821820820,[w32,w3,w2,w4,w5,w6,w7,w8]⟩,
   ⟨50164064302,0x8a2821861820820,[w33,w1,w3,w4,w5,w6,w7,w8]⟩,
   ⟨49404370990,0x8a2861861820820,[w34,w1,w3,w2,w5,w6,w7,w8]⟩,
   ⟨49404370990,0x8a2861861820820,[w34,w4,w1,w3,w2,w5,w6,w7,w8]⟩,
   ⟨45812981802,0x8a2861861820820,[w35,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨45812981802,0x8a2861861820820,[w35,w6,w1,w3,w2,w4,w5,w7,w8]⟩,
   ⟨41449840678,0x862861861820820,[w36,w1,w3,w2,w4,w5,w6,w8]⟩,
   ⟨41449840678,0x822861861820820,[w36,w7,w1,w3,w2,w4,w5,w6,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumU : ((listedRoots_77.drop 4).take 1).flatMap (kidsLU 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8) = statesU := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma validU : (((listedRoots_77.drop 4).take 1).flatMap (kidsLU 50176122926 0x7ffffffffffffffffffffff 0x820820820820820 8)).all (fn_77 8 0) = true := by
  rw [enumU]
  exact all_of_pieces statesU (fn_77 8 0) [8] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma doneRoot : ((listedRoots_77.drop 4).take 1).all (fn_77 9 1) = true :=
  expand_refute 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 6 1 ((listedRoots_77.drop 4).take 1) (by decide +kernel) validB validU

end Branch77_4

def lanes_79 : List (ℕ × ℕ) := [(0x3cf00f3c, 8), (0xf00f00f3c, 8), (0xf3c000f3c, 8), (0xf3cf0003c, 8), (0x3cf0003c, 7), (0x3c000f3c, 7), (0x34d00d34, 7), (0x34d00034, 6), (0x34000d34, 6), (0xb00b00b2c, 6), (0xb00000b2c, 5)]
def inpw_79 : List W :=
  [packedInput 60 4194303 0x300600c0180300600c01803 0 0,
   packedInput 3840 0xfffffc00000 0xc0180300600c0180300600c 4398063550464 0,
   packedInput 15728640 0x3fffff00000000000 0x300600c0180300600c018030 0x1001000040001000 0,
   packedInput 1006632960 0x7fffffffc0000000000000000 0x400801002004008010020040 0x1040000000000040 0,
   packedInput 64424509440 0 0x780f01e03c0780f01e03c0780 0x1041041000001 0,
   packedInput 4363124996 0x1ffc00000001ffc00000 0x911222444889112224448891 0 0,
   packedInput 8726249992 0xffe000007ffffe000007ff 0x1002004008010020040080100 0x1041000000000 0,
   packedInput 17452499984 0x7ff000003ff80000000000000 0x20640c8190320640c81903206 0x1040000000000000 0,
   packedInput 34904999968 4192256 0x4688d11a2344688d11a234468 0 0]
abbrev fn_79 (k nu : ℕ) (s : St) : Bool := !noptF 65446874940 476054312 64970820628 0x7ffffffffffffffffffffffff 0x20820820820820820 k nu s.ls s.pz s.ws
abbrev rs_79 : List St := ((enumerateSublists inpw_79).filter (okRoot 0x7ffffffffffffffffffffffff 0x20820820820820820 0x248e38e28a2861861 9)).map (fun l => ⟨0, Nat.sub 0x248e38e28a2861861 (sumC l), l⟩)
abbrev listedRoots_79 : List St := rootsFromMasks inpw_79 0x248e38e28a2861861 [239, 247, 251, 253, 254, 255, 367, 375, 379, 381, 382, 383, 431, 439, 443, 445, 446, 447, 463, 471, 475, 477, 478, 479, 495, 503, 507, 509, 510, 511]

def lanes_80 : List (ℕ × ℕ) := [(0x3cf3c03c, 9), (0x71c71c01c, 8), (0xb2cb2c02c, 8), (0xf3c03c, 8), (0xf3cf0003c, 8), (0x3cf0003c, 7), (0x3c03c03c, 7), (0x34d00034, 6), (0xd34034, 6), (0x2cb2c02c, 7), (0x2c02c02c, 6), (0x1c71c01c, 7), (0x71c01c, 6), (0xe38038, 6)]
def inpw_80 : List W :=
  [packedInput 60 4194303 0x300600c0180300600c01803 0 0,
   packedInput 245760 0xfffffc00000 0xc0180300600c0180300600c 4399137030144 0,
   packedInput 15728640 0x3fffff00000000000 0x300600c0180300600c018030 0x1000001000000000 0,
   packedInput 1006632960 0x7fffffffc0000000000000000 0x400801002004008010020040 0x41000001000000040000 0,
   packedInput 64424509440 0 0x780f01e03c0780f01e03c0780 0x41041041041040040001 0,
   packedInput 4363141124 0x1ffc00000001ffc00000 0x911222444889112224448891 0x40000000000000000000 0,
   packedInput 8726282248 0xffe000007ff000000007ff 0x1042084108210420841082104 0x1040000000000 0,
   packedInput 17452564496 0x7ff000003ff800ffe00000000 0x2024048090120240480901202 0x1040000000001000 0,
   packedInput 34905128992 4192256 0x4688d11a2344688d11a234468 0x1040000000000000040 0]
abbrev fn_80 (k nu : ℕ) (s : St) : Bool := !noptF 65447116860 476135464 64970981396 0x7ffffffffffffffffffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_80 : List St := ((enumerateSublists inpw_80).filter (okRoot 0x7ffffffffffffffffffffffff 0x820820820820820820820 0x8e38a38a38e28a1861860 9)).map (fun l => ⟨0, Nat.sub 0x8e38a38a38e28a1861860 (sumC l), l⟩)
abbrev listedRoots_80 : List St := rootsFromMasks inpw_80 0x8e38a38a38e28a1861860 [239, 367, 431, 463, 495]

def lanes_81 : List (ℕ × ℕ) := [(0xf3c000f3c, 8)]
def inpw_81 : List W := mkInpw 66521665405 1560281961 lanes_81
abbrev fn_81 (k nu : ℕ) (s : St) : Bool := !noptF 66521665405 1560281961 64961383444 0x7ffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_81 : List St := ((enumerateSublists inpw_81).filter (okRoot 0x7ffffffffffffffffffffffff 32 32 8)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_81 : List St := rootsFromMasks inpw_81 32 [487, 491, 493, 494, 495]

def lanes_83 : List (ℕ × ℕ) := [(0x71c71c71c, 9)]
def inpw_83 : List W := mkInpw 31632775005 1566921545 lanes_83
abbrev fn_83 (k nu : ℕ) (s : St) : Bool := !noptF 31632775005 1566921545 30065853460 0xffffffffffffffffffffffffffffffff 32 k nu s.ls s.pz s.ws
abbrev rs_83 : List St := ((enumerateSublists inpw_83).filter (okRoot 0xffffffffffffffffffffffffffffffff 32 32 9)).map (fun l => ⟨0, Nat.sub 32 (sumC l), l⟩)
abbrev listedRoots_83 : List St := rootsFromMasks inpw_83 32 [927, 943, 951, 955, 957, 958, 959]

def lanes_84 : List (ℕ × ℕ) := [(0x1e79e79e, 10), (0x79e79e780, 10)]
def inpw_84 : List W := mkInpw 32723560350 476660488 lanes_84
abbrev fn_84 (k nu : ℕ) (s : St) : Bool := !noptF 32723560350 476660488 32246899862 0x7fffffffffffffffffffffffffffffffffff 2080 k nu s.ls s.pz s.ws
abbrev rs_84 : List St := ((enumerateSublists inpw_84).filter (okRoot 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev listedRoots_84 : List St := rootsFromMasks inpw_84 2080 []

def lanes_85 : List (ℕ × ℕ) := [(0xbaebae02e, 10), (0x2ebaebae, 10)]
def inpw_85 : List W := mkInpw 50176125870 203965224 lanes_85
abbrev fn_85 (k nu : ℕ) (s : St) : Bool := !noptF 50176125870 203965224 49972160646 0x7fffffffffffffffffffffffffffffffff 2080 k nu s.ls s.pz s.ws
abbrev rs_85 : List St := ((enumerateSublists inpw_85).filter (okRoot 0x7fffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev listedRoots_85 : List St := rootsFromMasks inpw_85 2080 []

def lanes_87 : List (ℕ × ℕ) := [(0xfbefbe, 11), (0x3cf3cf3c, 11), (0x3efbe03e, 10), (0x3ef80fbe, 10), (0x1e79e79e, 10), (0x3e03efbe, 10), (0x2ebaebae, 10), (0x36d80db6, 9), (0x2ebae02e, 9), (0x1e79e780, 9), (0x3cf3c03c, 9), (0x3c03cf3c, 9), (0x1e01e79e, 8), (0xf3cf3c, 10), (0xdb6db6, 9), (0xbaebae, 9), (0x3e03e03e, 8), (0x36d80036, 7), (0x1e780780, 7), (0xe38e00e, 7), (0x32c80032, 6), (0x16580580, 6), (0xe38e000, 6), (0x3cf00f3c, 8), (0x34d34d34, 8)]
def inpw_87 : List W := mkInpw 1056698302 476660520 lanes_87
abbrev fn_87 (k nu : ℕ) (s : St) : Bool := !noptF 1056698302 476660520 580037782 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_87 : List St := ((enumerateSublists inpw_87).filter (okRoot 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x238e59659249238a28638a28a28a1861861820 11)).map (fun l => ⟨0, Nat.sub 0x238e59659249238a28638a28a28a1861861820 (sumC l), l⟩)
abbrev listedRoots_87 : List St := rootsFromMasks inpw_87 0x238e59659249238a28638a28a28a1861861820 [975]

def lanes_88 : List (ℕ × ℕ) := [(0x3d03df7d, 10), (0xf3c03cf3c, 10), (0xf7d000f7d, 9), (0x3df7d, 9), (0xf3c000f3c, 8), (0x3c03cf3c, 9), (0x71c01c71c, 8), (0x3cf3c, 8), (0x3c03c03c, 7), (0x3c000f3c, 7), (0x1c01c71c, 7), (0xb00000b2c, 5), (0x34000d34, 6), (0x2c02c02c, 6), (0x34d34, 6), (0x2cb2c, 6), (0x1c71c, 6)]
def inpw_88 : List W := mkInpw 66521915261 1560367977 lanes_88
abbrev fn_88 (k nu : ℕ) (s : St) : Bool := !noptF 66521915261 1560367977 64961547284 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_88 : List St := ((enumerateSublists inpw_88).filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x249249249638e38a2862861820 10)).map (fun l => ⟨0, Nat.sub 0x249249249638e38a2862861820 (sumC l), l⟩)
abbrev listedRoots_88 : List St := rootsFromMasks inpw_88 0x249249249638e38a2862861820 [975]

def lanes_89 : List (ℕ × ℕ) := [(0xf3cf00f3c, 10), (0xf7d000f7d, 9), (0xf7df4003d, 9), (0xf3cf0003c, 8), (0xf3c000f3c, 8), (0x3cf00f3c, 8), (0x34d00d34, 7), (0xf00f00f3c, 8), (0x3cf0003c, 7), (0x3c000f3c, 7), (0x34d00034, 6), (0x34000d34, 6), (0xb00b00b2c, 6), (0xb00000b2c, 5)]
def inpw_89 : List W :=
  [packedInput 61 8589934591 0x180300600c0180300600c0180300600c01803 0 0,
   packedInput 3904 0x3fffffffe00000000 0x600c0180300600c0180300600c0180300600c 0x1001000000041000 0,
   packedInput 15990784 0x7fffffffc0000000000000000 0x180300600c0180300600c0180300600c018030 0x40040040000001000040 0,
   packedInput 1023410176 0x7ffffffffff8000000000000000000000000 0x20040080100200400801002004008010020040 0x41000000040000000000 0,
   packedInput 65498251264 0x3ff800000000000000000000000000000000000 0x3c0780f01e03c0780f01e03c0780f01e03c0780 0x41041001040000000 0,
   packedInput 1090781249 0x3ff800000003ff800001ffc00000ffe000007ff 0 0x41041041041041040001 0,
   packedInput 4363124996 0x1ffc00000000000007ff00000000000 0x48891122244488911222444889112224448891 0 0,
   packedInput 8726249992 0xffe00000000ffe003ff800000003ff800 0x80100200400801002004008010020040080100 0x41000001000000000 0,
   packedInput 17452499984 0x7ff000000007ff0000000000000000000000 0x10320640c8190320640c8190320640c81903206 0x41000000000000000000 0,
   packedInput 34904999968 8585740288 0x2344688d11a2344688d11a2344688d11a234468 0 0]
abbrev fn_89 (k nu : ℕ) (s : St) : Bool := !noptF 66537656189 1566835561 64970820628 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k nu s.ls s.pz s.ws
abbrev rs_89 : List St := ((enumerateSublists inpw_89).filter (okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9649248e38a38a28a1860 10)).map (fun l => ⟨0, Nat.sub 0x9649248e38a38a28a1860 (sumC l), l⟩)
abbrev listedRoots_89 : List St := rootsFromMasks inpw_89 0x9649248e38a38a28a1860 [975, 983, 987, 989, 990, 991]

def lanes_91 : List (ℕ × ℕ) := [(0x3ef80fbe, 10), (0xf3cf00f3c, 10)]
def inpw_91 : List W := mkInpw 67628437438 476578600 lanes_91
abbrev fn_91 (k nu : ℕ) (s : St) : Bool := !noptF 67628437438 476578600 67151858838 0x3fffffffffffffffffffffffffffffffffffff 2080 k nu s.ls s.pz s.ws
abbrev rs_91 : List St := ((enumerateSublists inpw_91).filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
abbrev listedRoots_91 : List St := rootsFromMasks inpw_91 2080 [975]

def lanes_92 : List (ℕ × ℕ) := [(0xbaebae02e, 10), (0x3cf3c03c, 9)]
def inpw_92 : List W := mkInpw 67628687422 476659752 lanes_92
abbrev fn_92 (k nu : ℕ) (s : St) : Bool := !noptF 67628687422 476659752 67152027670 0x3fffffffffffffffffffffffffffffffffffff 2080 k nu s.ls s.pz s.ws
abbrev rs_92 : List St := ((enumerateSublists inpw_92).filter (okRoot 0x3fffffffffffffffffffffffffffffffffffff 2080 2144 10)).map (fun l => ⟨0, Nat.sub 2144 (sumC l), l⟩)
abbrev listedRoots_92 : List St := rootsFromMasks inpw_92 2144 [751]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_0 : rs_0 = listedRoots_0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 116508 82696 33812 1048575 0 0 5 lanes_0 inpw_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : listedRoots_0.all (fn_0 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_2 : rs_2 = listedRoots_2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_2 : checkNode 216372 82208 134164 1048575 0 0 5 lanes_2 inpw_2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_2 : listedRoots_2.all (fn_2 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_5 : rs_5 = listedRoots_5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_5 : checkNode 7456512 6374144 1082368 262143 0 0 5 lanes_5 inpw_5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_5 : listedRoots_5.all (fn_5 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_10 : rs_10 = listedRoots_10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 647495718 67633184 579862534 262143 0 0 4 lanes_10 inpw_10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : listedRoots_10.all (fn_10 4 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_15 : rs_15 = listedRoots_15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_15 : checkNode 47244643116 808 47244642308 1048575 0 0 4 lanes_15 inpw_15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_15 : listedRoots_15.all (fn_15 4 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_16 : rs_16 = listedRoots_16 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_16 : checkNode 249660 82728 166932 68719476735 32 33 7 lanes_16 inpw_16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_16 : listedRoots_16.all (fn_16 7 1) = true :=
  all_of_pieces listedRoots_16 (fn_16 7 1) [19, 1] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_17 : rs_17 = listedRoots_17 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_17 : checkNode 3728270 2638600 1089670 68719476735 32 32 6 lanes_17 inpw_17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_17 : listedRoots_17.all (fn_17 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_18 : rs_18 = listedRoots_18 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_18 : checkNode 7456540 6374152 1082388 34359738367 32 32 6 lanes_18 inpw_18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_18 : listedRoots_18.all (fn_18 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_21 : rs_21 = listedRoots_21 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_21 : checkNode 13847860 4276512 9571348 34359738367 32 32 6 lanes_21 inpw_21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_21 : listedRoots_21.all (fn_21 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_22 : rs_22 = listedRoots_22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_22 : checkNode 14110773 4542497 9568276 34359738367 32 32 6 lanes_22 inpw_22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_22 : listedRoots_22.all (fn_22 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_25 : rs_25 = listedRoots_25 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_25 : checkNode 15978240 6374144 9604096 68719476735 32 32 6 lanes_25 inpw_25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_25 : listedRoots_25.all (fn_25 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_27 : rs_27 = listedRoots_27 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_27 : checkNode 469878556 469844744 33812 4294967295 32 32 6 lanes_27 inpw_27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_27 : listedRoots_27.all (fn_27 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_31 : rs_31 = listedRoots_31 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_31 : checkNode 783810606 203948072 579862534 68719476735 32 32 5 lanes_31 inpw_31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_31 : listedRoots_31.all (fn_31 5 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_35 : rs_35 = listedRoots_35 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_35 : checkNode 1006878780 469844008 537034772 34359738367 32 32 6 lanes_35 inpw_35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_35 : listedRoots_35.all (fn_35 6 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_37 : rs_37 = listedRoots_37 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_37 : checkNode 47256177452 2097960 47254079492 34359738367 32 32 5 lanes_37 inpw_37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_37 : listedRoots_37.all (fn_37 5 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_38 : rs_38 = listedRoots_38 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_38 : checkNode 253821 86889 166932 0x3fffffffffffff 32 32 8 lanes_38 inpw_38 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_38 : listedRoots_38.all (fn_38 8 1) = true :=
  all_of_pieces listedRoots_38 (fn_38 8 1) [3, 1] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_40 : rs_40 = listedRoots_40 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_40 : checkNode 477218588 476136200 1082388 0x3ffffffffffff 32 32 7 lanes_40 inpw_40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_40 : listedRoots_40.all (fn_40 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_41 : rs_41 = listedRoots_41 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_41 : checkNode 886263092 339820832 546442260 0xffffffffffffff 32 32 7 lanes_41 inpw_41 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_41 : listedRoots_41.all (fn_41 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_42 : rs_42 = listedRoots_42 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_42 : checkNode 1040441406 469844008 570597398 0xffffffffffffff 32 32 7 lanes_42 inpw_42 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_42 : listedRoots_42.all (fn_42 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_44 : rs_44 = listedRoots_44 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_44 : checkNode 30072227612 6374152 30065853460 0xffffffffffffff 32 32 7 lanes_44 inpw_44 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_44 : listedRoots_44.all (fn_44 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_45 : rs_45 = listedRoots_45 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_45 : checkNode 30534649628 469844744 30064804884 0xffffffffffffff 32 32 7 lanes_45 inpw_45 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_45 : listedRoots_45.all (fn_45 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_47 : rs_47 = listedRoots_47 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 47994552364 203440168 47791112196 0x3fffffffffffff 32 32 7 lanes_47 inpw_47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : listedRoots_47.all (fn_47 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_49 : rs_49 = listedRoots_49 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 7722845 6640457 1082388 0x7fffffffffffff 32 32 7 lanes_49 inpw_49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : listedRoots_49.all (fn_49 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_52 : rs_52 = listedRoots_52 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 15978300 6374184 9604116 0xffffffffffffffff 0x820820820820820820820 0x8e38e38e38e28a28a2861 9 lanes_52 inpw_52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : listedRoots_52.all (fn_52 9 1) = true :=
  all_of_pieces listedRoots_52 (fn_52 9 1) [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by
    simp only [PieceProofs]
    repeat' apply And.intro
    all_goals decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_53 : rs_53 = listedRoots_53 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 503441310 469844744 33596566 0xffffffffffffffff 32 32 7 lanes_53 inpw_53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : listedRoots_53.all (fn_53 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_54 : rs_54 = listedRoots_54 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 511305600 476660480 34645120 0xfffffffffffffff 34905131040 37086701665 8 lanes_54 inpw_54 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : listedRoots_54.all (fn_54 8 1) = true :=
  all_of_pieces listedRoots_54 (fn_54 8 1) [9, 16] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_55 : rs_55 = listedRoots_55 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 783999022 203964456 580034566 0x7fffffffffffffff 34905131040 38160443489 8 lanes_55 inpw_55 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : listedRoots_55.all (fn_55 8 1) = true :=
  all_of_pieces listedRoots_55 (fn_55 8 1) [11, 13, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_56 : rs_56 = listedRoots_56 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 920128950 340263200 579865750 0xfffffffffffffff 2233928386592 2442268383393 8 lanes_56 inpw_56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : listedRoots_56.all (fn_56 8 1) = true :=
  all_of_pieces listedRoots_56 (fn_56 8 1) [16, 8, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_57 : rs_57 = listedRoots_57 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_57 : checkNode 1006882620 469844776 537037844 0x7fffffffffffffff 32 32 8 lanes_57 inpw_57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_57 : listedRoots_57.all (fn_57 8 1) = true :=
  all_of_pieces listedRoots_57 (fn_57 8 1) [3, 2] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_58 : rs_58 = listedRoots_58 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_58 : checkNode 1022365500 476054312 546311188 0x7fffffffffffffff 32 32 7 lanes_58 inpw_58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_58 : listedRoots_58.all (fn_58 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_60 : rs_60 = listedRoots_60 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_60 : checkNode 32220243840 6898432 32213345408 0x7fffffffffffffff 32 32 7 lanes_60 inpw_60 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_60 : listedRoots_60.all (fn_60 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_63 : rs_63 = listedRoots_63 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_63 : checkNode 64440241980 6292264 64433949716 0xfffffffffffffff 32 33 7 lanes_63 inpw_63 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_63 : listedRoots_63.all (fn_63 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_64 : rs_64 = listedRoots_64 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_64 : checkNode 65431146300 469762856 64961383444 0x7fffffffffffffff 32 32 7 lanes_64 inpw_64 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_64 : listedRoots_64.all (fn_64 7 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_66 : rs_66 = listedRoots_66 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_66 : checkNode 30541989660 476136200 30065853460 0xffffffffffffffffffff 32 32 8 lanes_66 inpw_66 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_66 : listedRoots_66.all (fn_66 8 1) = true :=
  all_of_pieces listedRoots_66 (fn_66 8 1) [3, 1] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_67 : rs_67 = listedRoots_67 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_67 : checkNode 16244605 6640489 9604116 0xffffffffffffffffffffffff 0x20820820820820820820820820820 0x249249249248e38e38e28a38a1860 10 lanes_67 inpw_67 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_67 : listedRoots_67.all (fn_67 10 1) = true :=
  all_of_pieces listedRoots_67 (fn_67 10 1) [1, 1, 1, 1, 1] ⟨Branch67_0.doneRoot, by decide +kernel, Branch67_2.doneRoot, by decide +kernel, Branch67_4.doneRoot, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_68 : rs_68 = listedRoots_68 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_68 : checkNode 16510910 6898472 9612438 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820 0x9249249249238e38e38a29238e1860 10 lanes_68 inpw_68 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_68 : listedRoots_68.all (fn_68 10 1) = true :=
  all_of_pieces listedRoots_68 (fn_68 10 1) [1, 1, 1, 1, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_69 : rs_69 = listedRoots_69 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_69 : checkNode 511305630 476660488 34645142 0x7ffffffffffffffffffffffff 0x820820820820820820820820 0x8e38e38a28a28e38a28a1860 9 lanes_69 inpw_69 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_69 : listedRoots_69.all (fn_69 9 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_70 : rs_70 = listedRoots_70 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_70 : checkNode 784001966 203965224 580036742 0x7ffffffffffffffffffffffff 0x820820820820820820 0x9238e38a28e38a2820 9 lanes_70 inpw_70 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_70 : listedRoots_70.all (fn_70 9 1) = true :=
  all_of_pieces listedRoots_70 (fn_70 9 1) [1, 1, 1, 1, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_71 : rs_71 = listedRoots_71 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_71 : checkNode 1022611260 476136232 546475028 0x7ffffffffffffffffffffffff 0x820820820820820820820820820820820820 0x8e49248e39239248e38e28a38e38a28a1860 10 lanes_71 inpw_71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_71 : listedRoots_71.all (fn_71 10 1) = true :=
  all_of_pieces listedRoots_71 (fn_71 10 1) [1, 1, 1, 1, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_72 : rs_72 = listedRoots_72 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_72 : checkNode 1023663997 486626153 537037844 0x7ffffffffffffffffffffff 0x20820820820820820 0x238e38e38a18a2820 9 lanes_72 inpw_72 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_72 : listedRoots_72.all (fn_72 9 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_73 : rs_73 = listedRoots_73 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_73 : checkNode 1040445374 469844776 570600598 0x7ffffffffffffffffffffffff 0x820820820820820820 0x8e28e38e38a2861860 9 lanes_73 inpw_73 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_73 : listedRoots_73.all (fn_73 9 1) = true :=
  all_of_pieces listedRoots_73 (fn_73 9 1) [2, 2, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_74 : rs_74 = listedRoots_74 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_74 : checkNode 1056444350 476578600 579865750 0xfffffffffffffffffffffffff 32 32 9 lanes_74 inpw_74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_74 : listedRoots_74.all (fn_74 9 1) = true :=
  all_of_pieces listedRoots_74 (fn_74 9 1) [4, 1] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_75 : rs_75 = listedRoots_75 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_75 : checkNode 1056694334 476659752 580034582 0xfffffffffffffffffffffffff 32 32 9 lanes_75 inpw_75 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_75 : listedRoots_75.all (fn_75 9 1) = true :=
  all_of_pieces listedRoots_75 (fn_75 9 1) [2, 3] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_76 : rs_76 = listedRoots_76 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_76 : checkNode 32723560320 476660480 32246899840 0xfffffffffffffffffffffffff 0x20820820820820 0x238e38e28a1860 9 lanes_76 inpw_76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_76 : listedRoots_76.all (fn_76 9 1) = true :=
  all_of_pieces listedRoots_76 (fn_76 9 1) [3, 1, 1] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_77 : rs_77 = listedRoots_77 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_77 : checkNode 50176122926 203964456 49972158470 0x7ffffffffffffffffffffff 0x820820820820820 0x9238e28e2861860 9 lanes_77 inpw_77 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_77 : listedRoots_77.all (fn_77 9 1) = true :=
  all_of_pieces listedRoots_77 (fn_77 9 1) [3, 1, 1] ⟨by decide +kernel, by decide +kernel, Branch77_4.doneRoot, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_79 : rs_79 = listedRoots_79 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_79 : checkNode 65446874940 476054312 64970820628 0x7ffffffffffffffffffffffff 0x20820820820820820 0x248e38e28a2861861 9 lanes_79 inpw_79 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_79 : listedRoots_79.all (fn_79 9 1) = true :=
  all_of_pieces listedRoots_79 (fn_79 9 1) [6, 3, 4, 1, 4, 3, 3, 1, 5] (by
    simp only [PieceProofs]
    repeat' apply And.intro
    all_goals decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_80 : rs_80 = listedRoots_80 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_80 : checkNode 65447116860 476135464 64970981396 0x7ffffffffffffffffffffffff 0x820820820820820820820 0x8e38a38a38e28a1861860 9 lanes_80 inpw_80 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_80 : listedRoots_80.all (fn_80 9 1) = true :=
  all_of_pieces listedRoots_80 (fn_80 9 1) [4, 1] ⟨by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_81 : rs_81 = listedRoots_81 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_81 : checkNode 66521665405 1560281961 64961383444 0x7ffffffffffffffffffffffff 32 32 8 lanes_81 inpw_81 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_81 : listedRoots_81.all (fn_81 8 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_83 : rs_83 = listedRoots_83 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_83 : checkNode 31632775005 1566921545 30065853460 0xffffffffffffffffffffffffffffffff 32 32 9 lanes_83 inpw_83 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_83 : listedRoots_83.all (fn_83 9 1) = true :=
  all_of_pieces listedRoots_83 (fn_83 9 1) [1, 3, 3] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_84 : rs_84 = listedRoots_84 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_84 : checkNode 32723560350 476660488 32246899862 0x7fffffffffffffffffffffffffffffffffff 2080 2080 10 lanes_84 inpw_84 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_84 : listedRoots_84.all (fn_84 10 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_85 : rs_85 = listedRoots_85 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_85 : checkNode 50176125870 203965224 49972160646 0x7fffffffffffffffffffffffffffffffff 2080 2080 10 lanes_85 inpw_85 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_85 : listedRoots_85.all (fn_85 10 1) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_87 : rs_87 = listedRoots_87 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_87 : checkNode 1056698302 476660520 580037782 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820820820820820 0x238e59659249238a28638a28a28a1861861820 11 lanes_87 inpw_87 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_87 : listedRoots_87.all (fn_87 11 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_88 : rs_88 = listedRoots_88 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_88 : checkNode 66521915261 1560367977 64961547284 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820820820820820820 0x249249249638e38a2862861820 10 lanes_88 inpw_88 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_88 : listedRoots_88.all (fn_88 10 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_89 : rs_89 = listedRoots_89 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 66537656189 1566835561 64970820628 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9649248e38a38a28a1860 10 lanes_89 inpw_89 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : listedRoots_89.all (fn_89 10 1) = true :=
  all_of_pieces listedRoots_89 (fn_89 10 1) [1, 1, 1, 1, 1, 1] (by
    simp only [PieceProofs]
    repeat' apply And.intro
    all_goals decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_91 : rs_91 = listedRoots_91 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_91 : checkNode 67628437438 476578600 67151858838 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 10 lanes_91 inpw_91 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_91 : listedRoots_91.all (fn_91 10 1) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma roots_92 : rs_92 = listedRoots_92 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 67628687422 476659752 67152027670 0x3fffffffffffffffffffffffffffffffffffff 2080 2144 10 lanes_92 inpw_92 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : listedRoots_92.all (fn_92 10 1) = true := by decide +kernel

lemma sub_15 : SubRefute 47244643116 4 1 :=
  prove_submat chk_15 (ball_nil) ((congrArg (fun states : List St => states.all (fn_15 4 1)) roots_15).trans ok_15)

lemma relabel_58254_4 : SubRefute 58254 4 1 :=
  transfer_subRefute [(1,32),(1,29),(1,26),(1,23),(1,20),(1,17),(1,14),(1,5),(1,4),(3,8),(7,33),(7,30),(7,27),(7,24),(7,21),(7,18),(7,15),(7,11),(7,10),(13,35),(13,34),(13,31),(13,28),(13,25),(13,22),(13,19),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma sub_0 : SubRefute 116508 5 1 :=
  prove_submat chk_0 (ball_nil) ((congrArg (fun states : List St => states.all (fn_0 5 1)) roots_0).trans ok_0)

lemma sub_27 : SubRefute 469878556 6 1 :=
  prove_submat chk_27 (ball_cons sub_0 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_27 6 1)) roots_27).trans ok_27)

lemma relabel_120669_6 : SubRefute 120669 6 1 :=
  transfer_subRefute [(0,28),(0,25),(0,22),(0,19),(0,13),(0,7),(0,5),(0,1),(2,10),(3,16),(6,26),(6,23),(6,20),(6,17),(6,11),(9,14),(12,27),(12,24),(12,21),(12,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma sub_45 : SubRefute 30534649628 7 1 :=
  prove_submat chk_45 (ball_cons sub_27 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_45 7 1)) roots_45).trans ok_45)

lemma relabel_128991_7 : SubRefute 128991 7 1 :=
  transfer_subRefute [(0,28),(0,22),(0,13),(0,33),(0,30),(0,24),(0,18),(0,6),(0,26),(0,20),(0,11),(0,1),(0,34),(0,31),(0,25),(0,19),(0,7),(0,32),(0,29),(0,23),(0,17),(0,5),(2,10),(3,16),(9,14),(12,27),(12,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_183084_5 : SubRefute 183084 5 1 :=
  transfer_subRefute [(2,15),(3,14),(4,5),(4,16),(4,17),(8,9),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_187245_6 : SubRefute 187245 6 1 :=
  transfer_subRefute [(0,27),(0,24),(0,21),(0,18),(0,12),(0,28),(0,25),(0,22),(0,19),(0,13),(0,7),(0,5),(0,3),(0,9),(0,8),(0,14),(0,16),(0,11),(0,2),(0,15),(0,10),(0,6),(0,26),(0,23),(0,20),(0,17),(0,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_195567_7 : SubRefute 195567 7 1 :=
  transfer_subRefute [(0,27),(0,21),(0,12),(0,28),(0,22),(0,13),(0,34),(0,31),(0,25),(0,19),(0,7),(0,32),(0,29),(0,23),(0,17),(0,4),(1,33),(1,30),(1,24),(1,18),(1,6),(1,26),(1,20),(1,11),(1,2),(1,15),(1,10),(3,9),(3,8),(3,14),(3,16),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma sub_2 : SubRefute 216372 5 1 :=
  prove_submat chk_2 (ball_nil) ((congrArg (fun states : List St => states.all (fn_2 5 1)) roots_2).trans ok_2)

lemma relabel_13844532_5 : SubRefute 13844532 5 1 :=
  transfer_subRefute [(2,4),(8,9),(8,12),(8,18),(8,21),(8,23),(8,11),(8,15),(8,20),(8,10),(8,13),(8,19),(8,22),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma sub_22 : SubRefute 14110773 6 1 :=
  prove_submat chk_22 (ball_cons relabel_13844532_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_22 6 1)) roots_22).trans ok_22)

lemma relabel_220533_6 : SubRefute 220533 6 1 :=
  transfer_subRefute [(2,4),(6,18),(6,10),(6,20),(6,13),(6,8),(6,22),(6,19),(6,11),(6,23),(6,21),(6,15),(6,9),(6,7),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_233016_5 : SubRefute 233016 5 1 :=
  transfer_subRefute [(2,3),(2,14),(2,15),(4,17),(5,16),(8,9),(10,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_237177_6 : SubRefute 237177 6 1 :=
  transfer_subRefute [(0,12),(2,3),(2,16),(2,5),(2,14),(2,9),(2,22),(2,19),(2,11),(2,20),(2,13),(2,8),(2,7),(2,6),(2,18),(2,10),(2,23),(2,21),(2,15),(2,4),(2,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma sub_16 : SubRefute 249660 7 1 :=
  prove_submat chk_16 (ball_cons relabel_183084_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_16 7 1)) roots_16).trans ok_16)

lemma sub_38 : SubRefute 253821 8 1 :=
  prove_submat chk_38 (ball_cons sub_16 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_38 8 1)) roots_38).trans ok_38)

lemma sub_10 : SubRefute 647495718 4 1 :=
  prove_submat chk_10 (ball_nil) ((congrArg (fun states : List St => states.all (fn_10 4 1)) roots_10).trans ok_10)

lemma relabel_9963942_4 : SubRefute 9963942 4 1 :=
  transfer_subRefute [(7,25),(7,21),(7,16),(7,13),(7,10),(7,8),(7,26),(7,22),(7,17),(7,14),(7,11),(7,29),(7,28),(7,27),(7,24),(7,18),(7,15),(7,12),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma sub_31 : SubRefute 783810606 5 1 :=
  prove_submat chk_31 (ball_cons sub_10 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_31 5 1)) roots_31).trans ok_31)

lemma relabel_10226151_5 : SubRefute 10226151 5 1 :=
  transfer_subRefute [(0,3),(1,2),(6,21),(6,14),(6,10),(6,7),(6,20),(6,25),(6,17),(6,13),(6,9),(8,19),(8,26),(8,18),(8,27),(8,22),(8,15),(8,11),(8,23),(8,29),(8,28),(8,24),(8,16),(8,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_12061614_5 : SubRefute 12061614 5 1 :=
  transfer_subRefute [(1,2),(7,20),(7,25),(7,17),(7,13),(7,9),(7,21),(7,27),(7,22),(7,15),(7,11),(7,23),(7,29),(7,28),(7,24),(7,16),(7,12),(7,8),(7,19),(7,26),(7,18),(7,14),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_13634868_4 : SubRefute 13634868 4 1 :=
  transfer_subRefute [(1,3),(1,4),(1,2),(8,19),(8,16),(8,13),(8,10),(8,20),(8,25),(8,21),(8,17),(8,14),(8,11),(8,23),(8,29),(8,28),(8,27),(8,24),(8,18),(8,15),(8,12),(8,9),(22,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma relabel_13897077_5 : SubRefute 13897077 5 1 :=
  transfer_subRefute [(0,3),(0,4),(0,2),(0,1),(6,21),(6,15),(6,11),(6,23),(6,29),(6,28),(6,24),(6,16),(6,12),(6,8),(6,19),(6,14),(6,10),(6,20),(6,25),(6,17),(6,13),(6,9),(6,7),(18,27),(18,22),(18,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_15732540_5 : SubRefute 15732540 5 1 :=
  transfer_subRefute [(1,4),(1,2),(8,19),(8,15),(8,11),(8,23),(8,29),(8,28),(8,24),(8,16),(8,12),(9,21),(9,27),(9,22),(9,26),(9,18),(9,14),(9,10),(9,20),(9,25),(9,17),(9,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_3727374_5 : SubRefute 3727374 5 1 :=
  transfer_subRefute [(1,10),(1,13),(1,4),(2,11),(2,15),(3,8),(3,9),(3,12),(3,18),(3,21),(3,14),(3,5),(16,19),(17,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_3993615_6 : SubRefute 3993615 6 1 :=
  transfer_subRefute [(0,18),(0,12),(1,20),(1,17),(1,15),(1,4),(2,23),(2,21),(2,16),(2,13),(3,22),(3,19),(3,14),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_5857302_4 : SubRefute 5857302 4 1 :=
  transfer_subRefute [(1,32),(1,29),(1,26),(1,23),(1,20),(1,11),(1,14),(1,5),(1,4),(1,33),(1,30),(1,27),(1,24),(1,21),(1,19),(1,8),(1,10),(1,13),(1,2),(1,35),(1,34),(1,31),(1,28),(1,25),(1,22),(1,9),(1,12),(1,15),(1,16),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_7454748_5 : SubRefute 7454748 5 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_7720989_6 : SubRefute 7720989 6 1 :=
  transfer_subRefute [(0,28),(0,25),(0,22),(0,8),(0,7),(0,6),(0,5),(0,1),(2,4),(2,10),(2,12),(2,27),(2,24),(2,21),(2,14),(2,3),(2,16),(2,9),(2,11),(2,13),(2,17),(2,18),(2,26),(2,23),(2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_3728256_5 : SubRefute 3728256 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,17),(2,20),(2,15),(3,6),(3,12),(3,18),(3,21),(3,14),(4,7),(4,10),(4,13),(8,9),(16,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_17 : SubRefute 3728270 6 1 :=
  prove_submat chk_17 (ball_cons relabel_3728256_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_17 6 1)) roots_17).trans ok_17)

lemma relabel_7987230_6 : SubRefute 7987230 6 1 :=
  transfer_subRefute [(2,13),(3,19),(4,7),(4,6),(4,5),(8,10),(8,12),(8,17),(8,18),(8,22),(8,9),(8,11),(8,16),(15,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_10117158_4 : SubRefute 10117158 4 1 :=
  transfer_subRefute [(13,25),(13,21),(13,16),(13,14),(13,26),(13,22),(13,17),(13,29),(13,28),(13,27),(13,24),(13,18),(13,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma relabel_10383399_5 : SubRefute 10383399 5 1 :=
  transfer_subRefute [(0,3),(1,2),(12,21),(12,14),(12,19),(12,26),(12,18),(12,27),(12,22),(12,15),(13,20),(13,25),(13,17),(13,23),(13,29),(13,28),(13,24),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_11182122_4 : SubRefute 11182122 4 1 :=
  transfer_subRefute [(1,2),(8,10),(8,13),(8,32),(8,29),(8,26),(8,23),(8,11),(8,14),(8,16),(8,17),(8,35),(8,34),(8,31),(8,28),(8,25),(8,22),(8,20),(8,19),(9,12),(9,15),(9,33),(9,30),(9,27),(9,24),(9,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_11714604_5 : SubRefute 11714604 5 1 :=
  transfer_subRefute [(2,17),(2,4),(2,3),(2,14),(2,5),(2,16),(2,20),(2,11),(2,15),(8,9),(8,12),(8,18),(8,21),(10,13),(10,19),(10,22),(10,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_11980845_6 : SubRefute 11980845 6 1 :=
  transfer_subRefute [(0,12),(2,17),(3,16),(3,15),(3,4),(5,14),(20,23),(21,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma sub_21 : SubRefute 13847860 6 1 :=
  prove_submat chk_21 (ball_cons sub_2 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_21 6 1)) roots_21).trans ok_21)

lemma relabel_12247086_6 : SubRefute 12247086 6 1 :=
  transfer_subRefute [(1,20),(1,4),(3,14),(3,5),(3,8),(3,7),(3,6),(10,12),(10,15),(10,17),(10,11),(10,13),(10,23),(16,18),(16,19),(16,22),(16,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_21

lemma relabel_13312050_5 : SubRefute 13312050 5 1 :=
  transfer_subRefute [(1,4),(1,2),(8,9),(8,12),(8,18),(8,21),(8,23),(8,17),(8,11),(8,15),(8,20),(8,22),(8,14),(8,19),(8,16),(10,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_13578291_6 : SubRefute 13578291 6 1 :=
  transfer_subRefute [(1,2),(12,18),(13,20),(13,19),(13,14),(16,22),(17,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_14377014_6 : SubRefute 14377014 6 1 :=
  transfer_subRefute [(1,23),(1,4),(1,17),(1,2),(1,11),(1,13),(1,20),(1,10),(1,12),(1,15),(1,18),(1,19),(1,22),(1,16),(1,14),(1,8),(1,7),(1,6),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_21

lemma relabel_14909496_5 : SubRefute 14909496 5 1 :=
  transfer_subRefute [(2,5),(2,16),(2,3),(2,14),(2,20),(2,23),(2,10),(2,13),(2,19),(2,22),(2,9),(2,12),(2,18),(2,21),(2,8),(2,11),(2,17),(2,4),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_15175737_6 : SubRefute 15175737 6 1 :=
  transfer_subRefute [(0,27),(0,24),(0,21),(0,8),(0,7),(0,6),(0,5),(0,3),(0,9),(0,11),(0,13),(0,17),(0,4),(0,15),(0,10),(0,12),(0,28),(0,25),(0,22),(0,14),(0,18),(0,26),(0,23),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_15441978_6 : SubRefute 15441978 6 1 :=
  transfer_subRefute [(1,2),(1,4),(1,20),(1,23),(1,15),(1,7),(1,6),(1,5),(1,14),(1,18),(1,22),(1,21),(1,9),(1,11),(1,16),(1,19),(1,3),(1,8),(1,10),(1,12),(1,17),(1,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_15974460_7 : SubRefute 15974460 7 1 :=
  transfer_subRefute [(2,4),(8,12),(8,20),(8,10),(8,18),(8,22),(9,13),(9,21),(11,19),(11,23),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_16

lemma relabel_16240701_8 : SubRefute 16240701 8 1 :=
  transfer_subRefute [(2,4),(6,7),(6,13),(6,22),(6,8),(6,18),(9,19),(9,23),(9,11),(9,21),(10,20),(14,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_38

lemma relabel_3994560_6 : SubRefute 3994560 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,4),(2,7),(3,6),(3,26),(3,23),(3,20),(3,15),(3,10),(3,12),(3,28),(3,25),(3,22),(3,19),(8,14),(8,16),(8,17),(8,18),(8,27),(8,24),(8,21),(8,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_5858688_5 : SubRefute 5858688 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,17),(2,20),(2,15),(2,19),(2,16),(2,8),(2,3),(2,6),(2,12),(2,18),(2,21),(2,22),(2,14),(2,9),(2,13),(2,10),(4,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_6124992_6 : SubRefute 6124992 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(3,6),(3,28),(3,25),(3,22),(3,9),(3,12),(3,26),(3,23),(3,20),(3,15),(3,17),(3,18),(3,27),(3,24),(3,21),(3,19),(4,7),(8,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma sub_5 : SubRefute 7456512 5 1 :=
  prove_submat chk_5 (ball_nil) ((congrArg (fun states : List St => states.all (fn_5 5 1)) roots_5).trans ok_5)

lemma sub_18 : SubRefute 7456540 6 1 :=
  prove_submat chk_18 (ball_cons sub_0 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_18 6 1)) roots_18).trans ok_18)

lemma relabel_7989120_6 : SubRefute 7989120 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,4),(2,7),(3,6),(3,12),(3,17),(3,18),(3,19),(8,14),(8,16),(8,22),(8,21),(8,9),(10,20),(10,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_18

lemma sub_40 : SubRefute 477218588 7 1 :=
  prove_submat chk_40 (ball_cons sub_18 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_40 7 1)) roots_40).trans ok_40)

lemma relabel_8255424_7 : SubRefute 8255424 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,12),(2,28),(2,25),(2,19),(2,3),(2,6),(2,26),(2,23),(2,17),(2,13),(2,4),(2,7),(8,14),(8,16),(8,22),(8,21),(8,9),(10,20),(10,15),(18,27),(18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_40

lemma relabel_11717376_4 : SubRefute 11717376 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,17),(2,32),(2,29),(2,26),(2,23),(2,35),(2,34),(2,31),(2,28),(2,25),(2,22),(2,20),(2,11),(2,33),(2,30),(2,27),(2,24),(2,21),(2,5),(2,10),(2,14),(2,8),(2,9),(2,3),(2,6),(2,12),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_12516288_7 : SubRefute 12516288 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,32),(2,29),(2,23),(2,33),(2,30),(2,24),(2,18),(2,27),(2,21),(2,9),(2,8),(2,14),(2,16),(2,13),(2,4),(2,7),(3,6),(3,26),(3,20),(3,15),(3,10),(3,12),(3,28),(3,22),(3,17),(3,34),(3,31),(3,25),(3,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_13847808_4 : SubRefute 13847808 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,3),(2,6),(2,12),(2,15),(2,17),(2,33),(2,30),(2,27),(2,24),(2,21),(2,20),(2,11),(2,32),(2,29),(2,26),(2,23),(2,35),(2,34),(2,31),(2,28),(2,25),(2,22),(2,5),(2,10),(9,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_14646720_7 : SubRefute 14646720 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,34),(2,31),(2,25),(2,19),(2,3),(2,6),(2,28),(2,22),(2,9),(2,12),(2,26),(2,20),(2,15),(2,13),(4,7),(8,16),(17,32),(17,29),(17,23),(17,33),(17,30),(17,24),(17,18),(17,27),(17,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_14913024_4 : SubRefute 14913024 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,5),(2,10),(3,6),(3,12),(3,15),(3,11),(3,32),(3,29),(3,26),(3,23),(3,33),(3,30),(3,27),(3,24),(3,21),(3,9),(3,8),(3,14),(3,17),(3,35),(3,34),(3,31),(3,28),(3,25),(3,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma sub_37 : SubRefute 47256177452 5 1 :=
  prove_submat chk_37 (ball_cons sub_15 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_37 5 1)) roots_37).trans ok_37)

lemma relabel_15445632_5 : SubRefute 15445632 5 1 :=
  transfer_subRefute [(2,4),(2,7),(2,20),(2,17),(2,35),(2,34),(2,31),(2,28),(2,25),(2,19),(2,21),(2,9),(2,8),(2,13),(2,23),(2,33),(2,30),(2,27),(2,24),(2,18),(2,16),(2,5),(2,10),(3,6),(3,12),(3,14),(3,15),(3,11),(3,32),(3,29),(3,26),(3,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma sub_25 : SubRefute 15978240 6 1 :=
  prove_submat chk_25 (ball_cons sub_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_25 6 1)) roots_25).trans ok_25)

lemma sub_44 : SubRefute 30072227612 7 1 :=
  prove_submat chk_44 (ball_cons sub_18 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_44 7 1)) roots_44).trans ok_44)

lemma relabel_16510848_7 : SubRefute 16510848 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,32),(2,29),(2,26),(2,23),(2,33),(2,30),(2,27),(2,24),(2,18),(2,17),(2,34),(2,31),(2,28),(2,25),(2,19),(2,3),(2,6),(2,12),(2,13),(2,4),(2,7),(8,14),(8,16),(8,22),(8,21),(8,9),(10,20),(10,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_44

lemma sub_66 : SubRefute 30541989660 8 1 :=
  prove_submat chk_66 (ball_cons sub_40 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_66 8 1)) roots_66).trans ok_66)

lemma relabel_16777152_8 : SubRefute 16777152 8 1 :=
  transfer_subRefute [(2,5),(2,11),(2,32),(2,29),(2,23),(2,33),(2,30),(2,24),(2,12),(2,28),(2,19),(2,3),(2,6),(2,26),(2,17),(2,34),(2,31),(2,25),(2,13),(2,4),(2,7),(8,14),(8,16),(8,22),(8,21),(8,9),(10,20),(10,15),(18,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_66

lemma sub_49 : SubRefute 7722845 7 1 :=
  prove_submat chk_49 (ball_cons sub_18 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_49 7 1)) roots_49).trans ok_49)

lemma relabel_11184810_5 : SubRefute 11184810 5 1 :=
  transfer_subRefute [(1,2),(7,20),(7,16),(7,14),(7,13),(7,32),(7,29),(7,26),(7,22),(7,17),(7,35),(7,34),(7,31),(7,28),(7,25),(7,19),(7,8),(9,21),(11,23),(15,33),(15,30),(15,27),(15,24),(15,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_11717420_6 : SubRefute 11717420 6 1 :=
  transfer_subRefute [(1,4),(1,5),(1,19),(1,22),(1,23),(2,20),(3,21),(7,10),(7,11),(13,16),(13,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_749912108_6 : SubRefute 749912108 6 1 :=
  transfer_subRefute [(1,4),(1,5),(1,19),(1,25),(1,28),(1,29),(1,7),(1,10),(1,16),(1,23),(2,20),(3,21),(8,11),(8,17),(8,13),(8,22),(8,26),(9,12),(9,18),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_238608398_6 : SubRefute 238608398 6 1 :=
  transfer_subRefute [(7,10),(7,16),(7,22),(7,25),(8,11),(8,17),(8,23),(8,26),(9,12),(9,18),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma relabel_238608384_5 : SubRefute 238608384 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(3,6),(3,12),(3,21),(3,14),(4,7),(4,13),(8,17),(8,23),(8,26),(8,9),(8,18),(8,24),(8,27),(10,19),(10,16),(10,22),(10,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_738377772_5 : SubRefute 738377772 5 1 :=
  transfer_subRefute [(2,15),(3,14),(4,5),(4,16),(4,20),(4,23),(4,26),(4,9),(4,12),(4,18),(4,21),(4,24),(4,27),(4,8),(4,11),(4,17),(10,13),(10,19),(10,22),(10,25),(10,28),(10,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_55 : SubRefute 783999022 8 1 :=
  prove_submat chk_55 (ball_cons relabel_749912108_6 (ball_cons relabel_238608398_6 (ball_cons relabel_238608384_5 (ball_cons relabel_738377772_5 (ball_cons sub_31 (ball_cons sub_10 (ball_nil))))))) ((congrArg (fun states : List St => states.all (fn_55 8 1)) roots_55).trans ok_55)

lemma relabel_12250030_8 : SubRefute 12250030 8 1 :=
  transfer_subRefute [(7,25),(7,16),(7,9),(7,27),(7,22),(7,11),(7,29),(7,28),(7,24),(7,12),(7,8),(7,26),(7,18),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_55

lemma relabel_886050100_6 : SubRefute 886050100 6 1 :=
  transfer_subRefute [(14,15),(14,18),(14,24),(14,27),(14,29),(14,17),(14,21),(14,26),(16,19),(16,25),(16,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_21

lemma sub_58 : SubRefute 1022365500 7 1 :=
  prove_submat chk_58 (ball_cons relabel_886050100_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_58 7 1)) roots_58).trans ok_58)

lemma relabel_14114165_7 : SubRefute 14114165 7 1 :=
  transfer_subRefute [(0,3),(0,1),(6,9),(6,7),(12,27),(12,19),(12,14),(12,26),(12,18),(12,21),(12,15),(12,13),(16,28),(16,24),(17,29),(17,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_58

lemma relabel_920125494_6 : SubRefute 920125494 6 1 :=
  transfer_subRefute [(1,11),(1,13),(1,18),(1,26),(1,22),(1,14),(1,19),(1,8),(1,7),(1,6),(1,3),(2,23),(4,17),(4,25),(4,10),(4,12),(4,15),(4,21),(4,27),(4,29),(16,24),(16,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_21

lemma relabel_374867328_5 : SubRefute 374867328 5 1 :=
  transfer_subRefute [(2,5),(2,11),(2,17),(2,23),(2,26),(2,9),(2,13),(2,19),(2,16),(2,22),(2,14),(2,20),(2,15),(2,21),(2,25),(2,10),(3,6),(3,12),(3,18),(3,24),(3,27),(3,28),(3,8),(4,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_872418612_5 : SubRefute 872418612 5 1 :=
  transfer_subRefute [(14,15),(14,18),(14,21),(14,24),(14,27),(14,29),(14,17),(14,20),(14,23),(14,26),(16,19),(16,22),(16,25),(16,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_851968050_5 : SubRefute 851968050 5 1 :=
  transfer_subRefute [(1,4),(1,2),(8,9),(8,12),(8,18),(8,24),(8,27),(8,29),(8,11),(8,15),(8,21),(8,26),(8,28),(10,13),(10,19),(10,16),(10,22),(10,14),(10,20),(10,25),(17,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma relabel_886046772_5 : SubRefute 886046772 5 1 :=
  transfer_subRefute [(2,4),(8,9),(8,12),(8,18),(8,24),(8,27),(8,29),(8,17),(8,23),(8,11),(8,15),(8,21),(8,26),(8,16),(8,22),(10,13),(10,19),(10,25),(10,28),(10,14),(10,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_2

lemma sub_56 : SubRefute 920128950 8 1 :=
  prove_submat chk_56 (ball_cons relabel_920125494_6 (ball_cons relabel_374867328_5 (ball_cons relabel_886050100_6 (ball_cons relabel_872418612_5 (ball_cons relabel_851968050_5 (ball_cons relabel_886046772_5 (ball_cons sub_10 (ball_nil)))))))) ((congrArg (fun states : List St => states.all (fn_56 8 1)) roots_56).trans ok_56)

lemma relabel_14380470_8 : SubRefute 14380470 8 1 :=
  transfer_subRefute [(13,25),(13,17),(13,29),(13,27),(13,21),(13,15),(14,26),(14,18),(16,28),(16,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_56

lemma sub_74 : SubRefute 1056444350 9 1 :=
  prove_submat chk_74 (ball_cons sub_56 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_74 9 1)) roots_74).trans ok_74)

lemma relabel_14646775_9 : SubRefute 14646775 9 1 :=
  transfer_subRefute [(0,3),(6,9),(12,27),(12,17),(12,29),(12,24),(12,14),(12,26),(12,16),(12,28),(12,18),(12,21),(12,13),(12,25),(12,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_74

lemma relabel_14913080_6 : SubRefute 14913080 6 1 :=
  transfer_subRefute [(1,4),(1,20),(1,23),(1,7),(1,10),(1,2),(1,5),(1,19),(1,22),(1,8),(1,11),(3,21),(3,9),(13,16),(13,14),(13,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma sub_52 : SubRefute 15978300 9 1 :=
  prove_submat chk_52 (ball_cons relabel_15974460_7 (ball_cons sub_16 (ball_cons relabel_11717420_6 (ball_cons relabel_14913080_6 (ball_cons sub_18 (ball_cons sub_21 (ball_cons sub_25 (ball_cons sub_5 (ball_cons relabel_13844532_5 (ball_cons relabel_7454748_5 (ball_cons sub_2 (ball_cons sub_0 (ball_cons relabel_14909496_5 (ball_cons relabel_183084_5 (ball_nil))))))))))))))) ((congrArg (fun states : List St => states.all (fn_52 9 1)) roots_52).trans ok_52)

lemma sub_67 : SubRefute 16244605 10 1 :=
  prove_submat chk_67 (ball_cons sub_52 (ball_cons relabel_16240701_8 (ball_cons sub_38 (ball_cons sub_49 (ball_cons sub_22 (ball_cons relabel_15974460_7 (ball_cons sub_16 (ball_cons relabel_14913080_6 (ball_cons sub_21 (ball_cons relabel_11717420_6 (ball_cons sub_18 (ball_cons sub_25 (ball_cons sub_5 (ball_cons relabel_14909496_5 (ball_cons relabel_13844532_5 (ball_cons relabel_7454748_5 (ball_cons sub_2 (ball_cons relabel_183084_5 (ball_cons sub_0 (ball_nil)))))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_67 10 1)) roots_67).trans ok_67)

lemma sub_68 : SubRefute 16510910 10 1 :=
  prove_submat chk_68 (ball_cons sub_52 (ball_cons relabel_12250030_8 (ball_cons relabel_14380470_8 (ball_cons sub_17 (ball_cons relabel_7989120_6 (ball_cons relabel_3728256_5 (ball_cons sub_16 (ball_cons relabel_15974460_7 (ball_cons relabel_14913080_6 (ball_cons sub_21 (ball_cons relabel_11717420_6 (ball_cons sub_18 (ball_cons sub_25 (ball_cons sub_5 (ball_cons sub_2 (ball_cons relabel_183084_5 (ball_cons sub_0 (ball_cons relabel_14909496_5 (ball_cons relabel_13844532_5 (ball_cons relabel_7454748_5 (ball_nil))))))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_68 10 1)) roots_68).trans ok_68)

lemma relabel_889195893_6 : SubRefute 889195893 6 1 :=
  transfer_subRefute [(2,4),(6,18),(6,19),(6,21),(6,25),(6,28),(6,14),(6,10),(6,20),(6,24),(6,12),(6,8),(6,22),(6,26),(6,16),(6,13),(6,9),(6,7),(11,23),(11,27),(11,29),(11,17),(11,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_1006636860_6 : SubRefute 1006636860 6 1 :=
  transfer_subRefute [(0,1),(0,3),(2,4),(8,22),(8,26),(8,16),(8,13),(8,9),(8,18),(8,19),(8,21),(8,25),(8,29),(8,17),(8,15),(8,11),(8,23),(8,27),(8,12),(10,20),(10,24),(10,28),(10,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_234938382_4 : SubRefute 234938382 4 1 :=
  transfer_subRefute [(1,32),(1,29),(1,26),(1,3),(1,8),(1,10),(1,13),(1,35),(1,34),(1,31),(1,28),(1,25),(1,33),(1,30),(1,27),(1,9),(1,12),(1,15),(1,11),(1,14),(1,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_436314138_4 : SubRefute 436314138 4 1 :=
  transfer_subRefute [(1,32),(1,29),(1,26),(1,25),(1,33),(1,30),(1,27),(1,9),(1,12),(1,15),(1,11),(1,14),(1,16),(1,5),(1,4),(1,2),(3,8),(3,10),(3,13),(3,35),(3,34),(3,31),(3,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_755159085_6 : SubRefute 755159085 6 1 :=
  transfer_subRefute [(0,27),(0,8),(0,7),(0,6),(0,5),(0,3),(0,9),(0,11),(0,13),(0,17),(0,4),(0,1),(2,15),(2,10),(2,12),(2,28),(2,29),(14,16),(14,18),(14,19),(14,20),(14,21),(14,22),(14,23),(14,24),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_788721711_7 : SubRefute 788721711 7 1 :=
  transfer_subRefute [(0,27),(0,8),(0,6),(0,1),(0,33),(0,30),(0,24),(0,26),(0,14),(0,16),(0,13),(0,34),(0,31),(0,25),(0,32),(0,29),(0,2),(0,15),(0,10),(0,11),(0,12),(0,28),(0,23),(0,22),(0,21),(0,20),(0,19),(0,18),(0,17),(0,4),(3,9),(3,7),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_939753528_5 : SubRefute 939753528 5 1 :=
  transfer_subRefute [(2,5),(2,16),(2,3),(2,14),(2,20),(2,23),(2,26),(2,29),(2,10),(2,13),(2,19),(2,22),(2,25),(2,28),(2,9),(2,12),(2,18),(2,21),(2,24),(2,27),(2,8),(2,11),(2,17),(2,4),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma relabel_956534841_6 : SubRefute 956534841 6 1 :=
  transfer_subRefute [(0,27),(0,8),(0,7),(0,6),(0,5),(0,3),(0,9),(0,11),(0,13),(0,17),(0,4),(0,15),(0,10),(0,12),(0,28),(0,14),(0,18),(0,19),(0,20),(0,21),(0,22),(0,23),(0,24),(0,26),(0,29),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_990097467_7 : SubRefute 990097467 7 1 :=
  transfer_subRefute [(0,27),(0,8),(0,6),(0,1),(0,33),(0,30),(0,24),(0,26),(0,23),(0,22),(0,21),(0,20),(0,19),(0,18),(0,17),(0,4),(0,15),(0,10),(0,11),(0,12),(0,28),(0,14),(0,13),(0,34),(0,31),(0,25),(0,32),(0,29),(0,2),(3,9),(3,7),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma sub_35 : SubRefute 1006878780 6 1 :=
  prove_submat chk_35 (ball_cons relabel_738377772_5 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_35 6 1)) roots_35).trans ok_35)

lemma sub_42 : SubRefute 1040441406 7 1 :=
  prove_submat chk_42 (ball_cons sub_35 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_42 7 1)) roots_42).trans ok_42)

lemma relabel_436315776_4 : SubRefute 436315776 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,32),(2,29),(2,26),(2,25),(2,33),(2,30),(2,27),(2,9),(2,8),(2,13),(2,35),(2,34),(2,31),(2,28),(2,3),(2,6),(2,12),(2,15),(2,11),(2,14),(2,16),(2,5),(2,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_939757056_4 : SubRefute 939757056 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,5),(2,10),(3,6),(3,12),(3,15),(3,11),(3,32),(3,29),(3,33),(3,30),(3,27),(3,9),(3,8),(3,14),(3,17),(3,35),(3,34),(3,31),(3,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma sub_53 : SubRefute 503441310 7 1 :=
  prove_submat chk_53 (ball_cons sub_27 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_53 7 1)) roots_53).trans ok_53)

lemma relabel_939757112_6 : SubRefute 939757112 6 1 :=
  transfer_subRefute [(1,4),(1,20),(1,23),(1,26),(1,29),(1,7),(1,10),(1,2),(1,5),(1,19),(1,22),(1,25),(1,28),(1,8),(1,11),(3,21),(3,24),(3,27),(3,9),(13,16),(13,14),(13,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_17

lemma sub_57 : SubRefute 1006882620 8 1 :=
  prove_submat chk_57 (ball_cons sub_16 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_57 8 1)) roots_57).trans ok_57)

lemma sub_72 : SubRefute 1023663997 9 1 :=
  prove_submat chk_72 (ball_cons sub_38 (ball_cons sub_57 (ball_cons sub_35 (ball_cons relabel_1006636860_6 (ball_cons sub_16 (ball_cons sub_27 (ball_cons relabel_738377772_5 (ball_cons relabel_872418612_5 (ball_cons sub_0 (ball_cons relabel_183084_5 (ball_cons sub_2 (ball_nil)))))))))))) ((congrArg (fun states : List St => states.all (fn_72 9 1)) roots_72).trans ok_72)

lemma sub_73 : SubRefute 1040445374 9 1 :=
  prove_submat chk_73 (ball_cons sub_57 (ball_cons sub_42 (ball_cons sub_53 (ball_cons sub_16 (ball_cons sub_27 (ball_cons relabel_1006636860_6 (ball_cons relabel_872418612_5 (ball_cons sub_2 (ball_cons relabel_183084_5 (ball_cons sub_0 (ball_cons sub_35 (ball_cons relabel_738377772_5 (ball_nil))))))))))))) ((congrArg (fun states : List St => states.all (fn_73 9 1)) roots_73).trans ok_73)

lemma relabel_374865942_4 : SubRefute 374865942 4 1 :=
  transfer_subRefute [(1,32),(1,29),(1,26),(1,5),(1,4),(1,33),(1,30),(1,27),(1,25),(1,2),(1,35),(1,34),(1,31),(1,28),(1,3),(8,10),(8,13),(8,16),(8,19),(9,12),(9,15),(9,18),(9,21),(9,22),(11,14),(11,17),(11,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_664535079_5 : SubRefute 664535079 5 1 :=
  transfer_subRefute [(0,3),(18,21),(24,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_31

lemma relabel_869007411_6 : SubRefute 869007411 6 1 :=
  transfer_subRefute [(1,2),(12,13),(12,15),(12,21),(12,27),(12,29),(12,23),(12,17),(12,25),(12,20),(12,26),(12,28),(12,22),(12,16),(12,24),(12,18),(14,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_903086133_6 : SubRefute 903086133 6 1 :=
  transfer_subRefute [(12,13),(12,15),(12,21),(12,27),(12,29),(12,17),(12,25),(12,28),(12,16),(12,24),(14,19),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_988282938_6 : SubRefute 988282938 6 1 :=
  transfer_subRefute [(0,1),(0,2),(0,3),(12,13),(12,15),(12,21),(14,19),(16,24),(16,28),(16,22),(17,25),(17,20),(17,27),(17,18),(17,26),(17,29),(17,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_1022361660_6 : SubRefute 1022361660 6 1 :=
  transfer_subRefute [(0,1),(0,3),(12,13),(12,15),(12,21),(12,18),(12,26),(12,14),(12,19),(12,27),(16,24),(16,28),(17,25),(17,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_22

lemma relabel_391906752_6 : SubRefute 391906752 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,18),(2,27),(2,25),(3,6),(3,28),(3,8),(3,16),(3,21),(3,23),(3,24),(3,26),(3,14),(3,19),(4,7),(9,12),(9,17),(9,22),(15,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_511182720_6 : SubRefute 511182720 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,13),(2,18),(2,23),(2,24),(2,25),(3,6),(3,12),(3,17),(3,22),(3,9),(3,28),(3,8),(3,16),(3,21),(3,27),(3,26),(3,14),(3,19),(4,7),(15,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_886050048_4 : SubRefute 886050048 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,19),(2,22),(2,5),(2,10),(3,6),(3,12),(3,15),(3,18),(3,21),(3,23),(3,35),(3,34),(3,31),(3,28),(9,14),(9,17),(9,20),(9,11),(9,32),(9,29),(9,33),(9,30),(9,27),(9,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_937168320_7 : SubRefute 937168320 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,34),(2,31),(2,25),(3,6),(3,28),(3,8),(3,16),(3,20),(3,15),(3,19),(4,7),(9,12),(9,13),(9,17),(9,21),(9,22),(14,18),(14,27),(14,23),(14,33),(14,30),(14,24),(14,26),(29,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_1056444288_7 : SubRefute 1056444288 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,34),(2,31),(2,25),(3,6),(3,12),(3,13),(3,17),(3,21),(3,27),(3,26),(3,14),(3,18),(3,22),(3,9),(3,28),(3,8),(3,16),(3,20),(3,15),(3,19),(4,7),(23,33),(23,30),(23,24),(29,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_903089525_7 : SubRefute 903089525 7 1 :=
  transfer_subRefute [(0,3),(0,1),(6,9),(6,7),(18,21),(18,19),(24,27),(24,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_58

lemma relabel_937168375_9 : SubRefute 937168375 9 1 :=
  transfer_subRefute [(0,3),(6,9),(18,21),(24,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_74

lemma relabel_255651840_6 : SubRefute 255651840 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(2,10),(2,19),(2,3),(2,6),(2,12),(2,28),(2,25),(4,7),(4,13),(8,17),(8,22),(8,23),(8,24),(8,26),(8,14),(8,16),(8,21),(8,9),(8,18),(8,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_511303680_6 : SubRefute 511303680 6 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(2,10),(2,19),(2,3),(2,6),(2,12),(2,21),(2,9),(2,18),(2,23),(2,24),(2,25),(4,7),(4,13),(8,17),(8,22),(8,27),(14,16),(14,28),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_749912064_4 : SubRefute 749912064 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,19),(2,22),(2,23),(2,35),(2,34),(2,31),(2,28),(2,26),(2,9),(2,15),(3,6),(3,12),(3,18),(3,21),(3,5),(3,10),(3,16),(3,20),(3,11),(3,17),(3,32),(3,29),(3,33),(3,30),(3,27),(8,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_801042432_7 : SubRefute 801042432 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(2,10),(2,19),(2,3),(2,6),(2,12),(2,28),(2,23),(2,33),(2,30),(2,24),(2,26),(2,14),(2,16),(2,21),(2,9),(2,18),(2,27),(2,8),(2,17),(2,34),(2,31),(2,25),(4,7),(4,13),(29,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_1056694272_7 : SubRefute 1056694272 7 1 :=
  transfer_subRefute [(2,5),(2,11),(2,20),(2,15),(2,10),(2,19),(2,3),(2,6),(2,12),(2,21),(2,9),(2,18),(2,22),(2,27),(2,8),(2,17),(2,34),(2,31),(2,25),(4,7),(4,13),(14,16),(14,28),(14,26),(23,33),(23,30),(23,24),(29,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_477216796_6 : SubRefute 477216796 6 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_27

lemma relabel_715825194_5 : SubRefute 715825194 5 1 :=
  transfer_subRefute [(1,2),(8,10),(8,13),(8,32),(8,29),(8,23),(8,11),(8,14),(8,16),(8,17),(8,35),(8,34),(8,31),(8,28),(8,26),(8,25),(8,20),(8,19),(9,12),(9,15),(9,33),(9,30),(9,27),(9,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_1022607420_8 : SubRefute 1022607420 8 1 :=
  transfer_subRefute [(2,4),(8,12),(8,20),(8,10),(8,18),(8,22),(9,13),(9,21),(11,19),(11,23),(14,16),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_57

lemma relabel_1039650877_9 : SubRefute 1039650877 9 1 :=
  transfer_subRefute [(2,4),(6,7),(6,13),(6,22),(6,8),(6,18),(9,19),(9,23),(9,11),(9,21),(10,20),(14,16),(26,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_72

lemma sub_75 : SubRefute 1056694334 9 1 :=
  prove_submat chk_75 (ball_cons relabel_1022607420_8 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_75 9 1)) roots_75).trans ok_75)

lemma sub_54 : SubRefute 511305600 8 1 :=
  prove_submat chk_54 (ball_cons relabel_7989120_6 (ball_cons relabel_511182720_6 (ball_cons relabel_238608384_5 (ball_cons relabel_374867328_5 (ball_cons sub_5 (ball_cons relabel_3728256_5 (ball_nil))))))) ((congrArg (fun states : List St => states.all (fn_54 8 1)) roots_54).trans ok_54)

lemma sub_69 : SubRefute 511305630 9 1 :=
  prove_submat chk_69 (ball_cons sub_54 (ball_cons sub_53 (ball_cons sub_40 (ball_cons relabel_477216796_6 (ball_cons sub_27 (ball_cons sub_18 (ball_cons relabel_7454748_5 (ball_cons sub_0 (ball_cons relabel_238608398_6 (ball_cons sub_17 (ball_cons relabel_511182720_6 (ball_cons relabel_7989120_6 (ball_cons relabel_374867328_5 (ball_cons sub_5 (ball_cons relabel_238608384_5 (ball_cons relabel_3728256_5 (ball_nil))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_69 9 1)) roots_69).trans ok_69)

lemma sub_70 : SubRefute 784001966 9 1 :=
  prove_submat chk_70 (ball_cons sub_55 (ball_cons relabel_12250030_8 (ball_cons relabel_749912108_6 (ball_cons relabel_11717420_6 (ball_cons relabel_738377772_5 (ball_cons relabel_183084_5 (ball_cons relabel_238608398_6 (ball_cons sub_17 (ball_cons relabel_238608384_5 (ball_cons relabel_3728256_5 (ball_cons sub_31 (ball_cons sub_10 (ball_nil))))))))))))) ((congrArg (fun states : List St => states.all (fn_70 9 1)) roots_70).trans ok_70)

lemma sub_41 : SubRefute 886263092 7 1 :=
  prove_submat chk_41 (ball_cons sub_21 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_41 7 1)) roots_41).trans ok_41)

lemma sub_71 : SubRefute 1022611260 10 1 :=
  prove_submat chk_71 (ball_cons sub_52 (ball_cons sub_57 (ball_cons relabel_1022607420_8 (ball_cons sub_40 (ball_cons sub_41 (ball_cons sub_58 (ball_cons relabel_1022361660_6 (ball_cons sub_35 (ball_cons relabel_1006636860_6 (ball_cons relabel_15974460_7 (ball_cons sub_16 (ball_cons relabel_477216796_6 (ball_cons sub_27 (ball_cons relabel_886050100_6 (ball_cons relabel_886046772_5 (ball_cons relabel_872418612_5 (ball_cons relabel_749912108_6 (ball_cons relabel_738377772_5 (ball_cons sub_25 (ball_cons sub_18 (ball_cons sub_5 (ball_cons relabel_7454748_5 (ball_cons sub_0 (ball_cons sub_21 (ball_nil))))))))))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_71 10 1)) roots_71).trans ok_71)

lemma sub_87 : SubRefute 1056698302 11 1 :=
  prove_submat chk_87 (ball_cons sub_68 (ball_cons sub_71 (ball_cons sub_75 (ball_cons sub_74 (ball_cons sub_69 (ball_cons sub_73 (ball_cons sub_70 (ball_cons sub_56 (ball_cons sub_55 (ball_cons sub_54 (ball_cons relabel_1022607420_8 (ball_cons sub_57 (ball_cons sub_53 (ball_cons sub_52 (ball_cons relabel_14380470_8 (ball_cons relabel_12250030_8 (ball_cons sub_42 (ball_cons relabel_920125494_6 (ball_cons relabel_511182720_6 (ball_cons relabel_238608398_6 (ball_cons relabel_851968050_5 (ball_cons relabel_374867328_5 (ball_cons relabel_238608384_5 (ball_cons sub_58 (ball_cons sub_41 (ball_nil)))))))))))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_87 11 1)) roots_87).trans ok_87)

lemma relabel_30064887552_4 : SubRefute 30064887552 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,5),(2,10),(2,11),(2,14),(2,3),(2,6),(2,12),(2,15),(8,9),(32,33),(34,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_45108166698_4 : SubRefute 45108166698 4 1 :=
  transfer_subRefute [(1,2),(8,10),(8,13),(8,16),(8,19),(9,12),(9,15),(9,18),(9,21),(11,14),(11,17),(11,20),(11,22),(11,23),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_60144222264_4 : SubRefute 60144222264 4 1 :=
  transfer_subRefute [(2,4),(8,10),(8,13),(8,16),(8,19),(8,22),(9,12),(9,15),(9,18),(9,21),(11,14),(11,17),(11,20),(11,23),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_15036056448_4 : SubRefute 15036056448 4 1 :=
  transfer_subRefute [(2,4),(2,7),(3,6),(3,12),(3,15),(3,18),(3,21),(3,9),(5,10),(5,13),(5,16),(5,19),(5,8),(11,14),(11,17),(11,20),(31,32),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_30072112896_4 : SubRefute 30072112896 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,16),(2,19),(2,22),(2,5),(2,10),(2,11),(2,14),(2,17),(2,20),(3,6),(3,12),(3,15),(3,18),(3,21),(34,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_15036056462_5 : SubRefute 15036056462 5 1 :=
  transfer_subRefute [(1,20),(1,11),(1,10),(1,7),(1,2),(1,23),(1,22),(1,19),(1,8),(1,5),(1,4),(3,21),(3,9),(31,32),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_30072112924_5 : SubRefute 30072112924 5 1 :=
  transfer_subRefute [(2,20),(3,21),(4,23),(4,22),(4,5),(10,11),(34,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_45108169386_5 : SubRefute 45108169386 5 1 :=
  transfer_subRefute [(1,2),(7,20),(7,19),(7,8),(9,21),(11,23),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma sub_63 : SubRefute 64440241980 7 1 :=
  prove_submat chk_63 (ball_cons sub_37 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_63 7 1)) roots_63).trans ok_63)

lemma relabel_49404185518_7 : SubRefute 49404185518 7 1 :=
  transfer_subRefute [(1,2),(1,4),(7,20),(7,10),(8,22),(8,19),(9,21),(11,23),(31,32),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_63

lemma relabel_60144225848_5 : SubRefute 60144225848 5 1 :=
  transfer_subRefute [(2,4),(8,10),(8,20),(8,22),(9,21),(11,23),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_23628177408_4 : SubRefute 23628177408 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(3,6),(3,12),(3,18),(3,21),(3,22),(3,9),(3,15),(3,19),(3,8),(3,14),(3,5),(3,10),(3,16),(11,17),(11,20),(31,32),(31,35),(31,34),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_30072225792_4 : SubRefute 30072225792 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,19),(2,22),(2,3),(2,6),(2,12),(2,18),(2,21),(2,5),(2,10),(2,16),(2,9),(2,15),(2,11),(2,17),(2,20),(8,14),(33,35),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_30072227584_6 : SubRefute 30072227584 6 1 :=
  transfer_subRefute [(9,14),(10,20),(11,12),(11,13),(11,18),(11,24),(11,27),(11,30),(11,33),(11,17),(11,19),(11,25),(11,28),(11,31),(11,34),(11,23),(11,26),(11,29),(11,32),(16,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_25

lemma sub_60 : SubRefute 32220243840 7 1 :=
  prove_submat chk_60 (ball_cons relabel_7989120_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_60 7 1)) roots_60).trans ok_60)

lemma sub_47 : SubRefute 47994552364 7 1 :=
  prove_submat chk_47 (ball_cons relabel_749912108_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_47 7 1)) roots_47).trans ok_47)

lemma relabel_15036113806_7 : SubRefute 15036113806 7 1 :=
  transfer_subRefute [(1,23),(1,16),(1,10),(1,7),(1,29),(1,28),(1,25),(1,19),(1,5),(1,4),(2,20),(3,21),(8,26),(8,22),(8,13),(8,17),(8,11),(9,27),(9,24),(9,18),(9,12),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_47256357676_7 : SubRefute 47256357676 7 1 :=
  transfer_subRefute [(8,26),(8,22),(8,16),(8,11),(8,29),(8,28),(8,25),(8,19),(8,13),(8,10),(9,27),(9,24),(9,18),(9,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_15270993934_7 : SubRefute 15270993934 7 1 :=
  transfer_subRefute [(1,23),(1,22),(1,19),(1,5),(1,4),(2,20),(3,21),(13,17),(13,16),(25,29),(25,28),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_50175934510_7 : SubRefute 50175934510 7 1 :=
  transfer_subRefute [(1,2),(1,4),(8,12),(8,16),(8,24),(8,28),(8,29),(8,23),(8,11),(8,15),(8,19),(9,13),(9,17),(9,25),(9,20),(9,10),(9,14),(9,18),(9,26),(9,22),(9,27),(9,21),(31,32),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_63

lemma sub_77 : SubRefute 50176122926 9 1 :=
  prove_submat chk_77 (ball_cons sub_55 (ball_cons sub_47 (ball_cons relabel_15270993934_7 (ball_cons relabel_50175934510_7 (ball_cons relabel_238608398_6 (ball_cons relabel_238608384_5 (ball_cons relabel_749912108_6 (ball_cons relabel_738377772_5 (ball_cons sub_31 (ball_cons sub_10 (ball_nil))))))))))) ((congrArg (fun states : List St => states.all (fn_77 9 1)) roots_77).trans ok_77)

lemma relabel_49404373934_9 : SubRefute 49404373934 9 1 :=
  transfer_subRefute [(7,25),(7,16),(7,9),(7,27),(7,22),(7,11),(7,29),(7,28),(7,24),(7,12),(7,8),(7,26),(7,18),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_77

lemma relabel_60144455224_7 : SubRefute 60144455224 7 1 :=
  transfer_subRefute [(2,4),(9,21),(9,27),(9,24),(9,18),(9,12),(10,20),(10,16),(10,14),(10,11),(10,23),(10,29),(10,28),(10,25),(10,19),(10,13),(22,26),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_47982837804_4 : SubRefute 47982837804 4 1 :=
  transfer_subRefute [(8,10),(8,13),(8,16),(8,19),(8,22),(8,25),(8,28),(8,29),(8,11),(8,14),(8,17),(8,20),(8,23),(8,26),(9,12),(9,15),(9,18),(9,21),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_61069066296_4 : SubRefute 61069066296 4 1 :=
  transfer_subRefute [(2,4),(8,10),(8,13),(8,16),(8,19),(8,22),(8,25),(8,28),(9,12),(9,15),(9,18),(9,21),(9,24),(9,27),(11,14),(11,17),(11,20),(11,23),(11,26),(11,29),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_61069069880_5 : SubRefute 61069069880 5 1 :=
  transfer_subRefute [(2,4),(8,10),(8,20),(8,22),(8,25),(8,28),(9,21),(9,24),(9,27),(11,23),(11,26),(11,29),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma sub_64 : SubRefute 65431146300 7 1 :=
  prove_submat chk_64 (ball_cons relabel_1006636860_6 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_64 7 1)) roots_64).trans ok_64)

lemma sub_81 : SubRefute 66521665405 8 1 :=
  prove_submat chk_81 (ball_cons sub_64 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_81 8 1)) roots_81).trans ok_81)

lemma relabel_61069299256_7 : SubRefute 61069299256 7 1 :=
  transfer_subRefute [(2,4),(9,21),(9,18),(9,12),(10,20),(10,16),(10,14),(10,11),(10,23),(10,22),(10,19),(10,13),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma relabel_30541987868_7 : SubRefute 30541987868 7 1 :=
  transfer_subRefute [(2,4),(8,11),(8,17),(8,20),(8,10),(8,13),(8,19),(8,22),(9,12),(9,18),(9,21),(14,16),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_45

lemma relabel_65446871100_7 : SubRefute 65446871100 7 1 :=
  transfer_subRefute [(2,4),(8,12),(8,16),(8,20),(8,10),(8,14),(8,18),(8,22),(9,13),(9,17),(9,21),(11,15),(11,19),(11,23),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_64

lemma sub_80 : SubRefute 65447116860 9 1 :=
  prove_submat chk_80 (ball_cons relabel_1022607420_8 (ball_cons relabel_30541987868_7 (ball_cons sub_47 (ball_cons relabel_15974460_7 (ball_cons relabel_65446871100_7 (ball_cons relabel_1022361660_6 (ball_cons sub_35 (ball_cons relabel_886046772_5 (ball_cons relabel_13844532_5 (ball_cons relabel_749912108_6 (ball_cons relabel_738377772_5 (ball_cons relabel_477216796_6 (ball_cons relabel_7454748_5 (ball_cons relabel_14909496_5 (ball_nil))))))))))))))) ((congrArg (fun states : List St => states.all (fn_80 9 1)) roots_80).trans ok_80)

lemma relabel_65431392060_9 : SubRefute 65431392060 9 1 :=
  transfer_subRefute [(2,4),(8,22),(8,18),(8,10),(8,20),(8,12),(9,21),(9,13),(11,23),(11,19),(14,16),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_80

lemma sub_88 : SubRefute 66521915261 10 1 :=
  prove_submat chk_88 (ball_cons sub_72 (ball_cons relabel_65431392060_9 (ball_cons sub_81 (ball_cons sub_38 (ball_cons sub_64 (ball_cons sub_57 (ball_cons sub_45 (ball_cons sub_16 (ball_cons sub_35 (ball_cons relabel_1006636860_6 (ball_cons sub_27 (ball_cons sub_15 (ball_cons relabel_872418612_5 (ball_cons relabel_738377772_5 (ball_cons sub_2 (ball_cons relabel_183084_5 (ball_cons sub_0 (ball_nil)))))))))))))))))) ((congrArg (fun states : List St => states.all (fn_88 10 1)) roots_88).trans ok_88)

lemma relabel_15270936576_4 : SubRefute 15270936576 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,19),(2,8),(2,14),(2,20),(2,11),(2,17),(2,23),(2,26),(2,5),(2,10),(2,16),(2,22),(2,25),(3,6),(3,12),(3,18),(3,24),(3,27),(9,15),(9,21),(31,32),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_23997186048_4 : SubRefute 23997186048 4 1 :=
  transfer_subRefute [(2,4),(2,7),(2,13),(2,19),(2,8),(2,14),(2,20),(2,11),(2,17),(2,23),(2,26),(2,5),(2,10),(2,16),(2,22),(2,9),(2,15),(2,21),(2,25),(3,6),(3,12),(3,18),(3,24),(3,27),(3,28),(31,32),(31,35),(31,34),(31,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_15

lemma relabel_15270936590_5 : SubRefute 15270936590 5 1 :=
  transfer_subRefute [(1,20),(1,11),(1,14),(1,17),(1,22),(1,25),(1,2),(1,23),(1,26),(1,5),(1,4),(3,21),(3,9),(3,12),(3,15),(3,18),(3,24),(3,27),(8,10),(8,13),(8,16),(8,19),(31,32),(31,35),(31,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_45812809770_5 : SubRefute 45812809770 5 1 :=
  transfer_subRefute [(1,2),(8,10),(8,13),(8,16),(8,19),(9,12),(9,15),(9,18),(9,24),(9,27),(9,21),(11,14),(11,17),(11,22),(11,26),(11,28),(11,29),(11,23),(20,25),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_47994372140_5 : SubRefute 47994372140 5 1 :=
  transfer_subRefute [(8,10),(8,13),(8,16),(8,19),(8,25),(8,28),(8,29),(8,11),(8,14),(8,17),(8,22),(8,26),(9,12),(9,15),(9,18),(9,24),(9,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_37

lemma relabel_63265308730_7 : SubRefute 63265308730 7 1 :=
  transfer_subRefute [(1,4),(1,2),(8,12),(8,16),(8,20),(8,23),(8,29),(8,11),(8,15),(8,19),(8,28),(9,13),(9,17),(9,21),(9,27),(10,14),(10,18),(10,22),(10,26),(10,25),(31,34),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_64

lemma relabel_64356089915_8 : SubRefute 64356089915 8 1 :=
  transfer_subRefute [(1,4),(1,2),(6,7),(6,12),(6,17),(6,22),(6,26),(6,25),(6,10),(6,15),(6,20),(6,23),(6,29),(6,11),(6,16),(6,21),(6,27),(6,9),(6,14),(6,19),(6,28),(6,8),(6,13),(6,18),(6,24),(31,34),(31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_81

lemma relabel_66537652285_8 : SubRefute 66537652285 8 1 :=
  transfer_subRefute [(2,4),(6,7),(6,12),(6,17),(6,22),(6,8),(6,13),(6,18),(9,14),(9,19),(9,23),(9,11),(9,16),(9,21),(10,15),(10,20),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_81

lemma relabel_32723437440_7 : SubRefute 32723437440 7 1 :=
  transfer_subRefute [(1,5),(1,17),(1,29),(1,33),(1,25),(1,2),(1,6),(1,18),(1,30),(1,34),(1,7),(1,4),(1,12),(1,20),(1,15),(1,23),(1,31),(3,11),(3,19),(8,16),(8,24),(8,32),(8,13),(8,21),(8,27),(8,26),(8,14),(8,22),(8,9),(8,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma sub_79 : SubRefute 65446874940 9 1 :=
  prove_submat chk_79 (ball_cons sub_58 (ball_cons sub_63 (ball_cons sub_64 (ball_cons relabel_65446871100_7 (ball_cons relabel_1022361660_6 (ball_cons relabel_1006636860_6 (ball_cons relabel_886050100_6 (ball_cons relabel_886046772_5 (ball_cons relabel_872418612_5 (ball_cons sub_37 (ball_cons sub_15 (ball_nil)))))))))))) ((congrArg (fun states : List St => states.all (fn_79 9 1)) roots_79).trans ok_79)

lemma sub_89 : SubRefute 66537656189 10 1 :=
  prove_submat chk_89 (ball_cons sub_79 (ball_cons sub_81 (ball_cons relabel_66537652285_8 (ball_cons relabel_65446871100_7 (ball_cons sub_64 (ball_cons sub_58 (ball_cons relabel_886050100_6 (ball_cons sub_63 (ball_cons relabel_1022361660_6 (ball_cons relabel_1006636860_6 (ball_cons relabel_886046772_5 (ball_cons relabel_872418612_5 (ball_cons sub_37 (ball_cons sub_15 (ball_nil))))))))))))))) ((congrArg (fun states : List St => states.all (fn_89 10 1)) roots_89).trans ok_89)

lemma sub_91 : SubRefute 67628437438 10 1 :=
  prove_submat chk_91 (ball_cons sub_74 (ball_cons sub_79 (ball_nil))) ((congrArg (fun states : List St => states.all (fn_91 10 1)) roots_91).trans ok_91)

lemma relabel_32723558400_7 : SubRefute 32723558400 7 1 :=
  transfer_subRefute [(1,5),(1,17),(1,29),(1,33),(1,7),(1,19),(1,3),(1,11),(1,23),(1,31),(2,6),(2,18),(2,30),(2,34),(2,25),(4,12),(4,24),(4,32),(4,13),(8,20),(8,15),(8,10),(8,22),(8,27),(9,21),(14,16),(14,28),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma relabel_66537902141_10 : SubRefute 66537902141 10 1 :=
  transfer_subRefute [(2,4),(6,7),(6,13),(6,22),(6,8),(6,18),(9,19),(9,23),(9,11),(9,21),(10,20),(14,16),(26,28),(32,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_88

lemma sub_92 : SubRefute 67628687422 10 1 :=
  prove_submat chk_92 (ball_cons sub_77 (ball_cons relabel_1022607420_8 (ball_nil))) ((congrArg (fun states : List St => states.all (fn_92 10 1)) roots_92).trans ok_92)

lemma sub_76 : SubRefute 32723560320 9 1 :=
  prove_submat chk_76 (ball_cons sub_54 (ball_cons relabel_32723437440_7 (ball_cons sub_60 (ball_cons relabel_511182720_6 (ball_cons relabel_7989120_6 (ball_cons relabel_238608384_5 (ball_cons relabel_3728256_5 (ball_cons relabel_374867328_5 (ball_cons sub_5 (ball_nil)))))))))) ((congrArg (fun states : List St => states.all (fn_76 9 1)) roots_76).trans ok_76)

lemma sub_83 : SubRefute 31632775005 9 1 :=
  prove_submat chk_83 (ball_cons sub_66 (ball_nil)) ((congrArg (fun states : List St => states.all (fn_83 9 1)) roots_83).trans ok_83)

lemma sub_84 : SubRefute 32723560350 10 1 :=
  prove_submat chk_84 (ball_cons sub_69 (ball_cons sub_76 (ball_nil))) ((congrArg (fun states : List St => states.all (fn_84 10 1)) roots_84).trans ok_84)

lemma sub_85 : SubRefute 50176125870 10 1 :=
  prove_submat chk_85 (ball_cons sub_77 (ball_cons sub_70 (ball_nil))) ((congrArg (fun states : List St => states.all (fn_85 10 1)) roots_85).trans ok_85)

def inpGeo : List W := [packedInput 0x3f 0x3fffffffffffff 0x1c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0007 0x40000000000040000040000000000001040000000000000000000001041040000000000041000040000000000040000000000001041041040000000001041041040000000000000000000000000041000000000000000000000000000000000000000001041041041041041041041040000000000000000000000000000000000000000000000000000000000000 0x0,
packedInput 0xfc0 0xfffffffffffffc0000000000000 0xe00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038000e00038 0x1041041041040000001041041041041040000000000041000000000001040000000000000041000000000000001041041041041041041040000000000000000001041041041041041000000000000041041041041041000000000000000000000000000000000000000000000000001041041041041041041041041041041040000000000000000000000000000 0x0,
packedInput 0x3f000 0x3fffffffffffff000000000000000000000000000 0x70001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c00070001c0 0x1041041041041041041040000001041041000000000000001041041041041041001000000000000000000000000000000001041041041041041041041041041041041000000000000000000000000000041040000000000000000000000000000000000000000000000000000000000000000000000000000001041041040000000000000000000 0x0,
packedInput 0xfc0000 0x3fffffffffffffffffc0000000000000000000000000000000000000000 0x18000600018000600018000600018000600018000600018000600018000600018000600018000600 0x1041041041041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000041041041041041041041041041041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041041041041041041 0x0,
packedInput 0x3f000000 0x3fffffffffffffffffc0000000000000000000000000000000000000000000000000000000000 0x60001800060001800060001800060001800060001800060001800060001800060001800060001800 0x41041041041041041041041041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041 0x0,
packedInput 0xfc0000000 0xffffc0000000000000000000000000000000000000000000000000000000000000000000000000000 0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000f8003e000 0x41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041 0x0,
packedInput 0x41041041 0xffffc0000000000000ffffc0000000000000ffffc000000003ffff000000000ffffc000000003ffff 0x0 0x41001041001041041041001040040041041041040041040041041041041041041041041041041041041041041041041041001041041041001040041040040041001040041041001001040041040041041041041000040001041040041001040040041041001040041041001001001040040040041001040040041001040041001040041001040040040040040001000041 0x0,
packedInput 0x82082082 0x3ffff000000000000000000000000000000000000000000000 0xa12428490a12428490a12428490a12428490a12428490a12428490a12428490a12428490a1242849 0x41000041001040000041001040000040000001041041041041040041000041001040040040040040041001040001000041001001000001000000040001040001000001000041000000000001041001040001001040041000041040041040001040040041000001001001001000040000001040041001040000041000000041000001041000001041041040041001040 0x0,
packedInput 0x104104104 0x3ffff000000000000000000000000000ffffc000000003ffff000000000000000000 0x108084202108084202108084202108084202108084202108084202108084202108084202108084202 0x1040001000000001000001040040000000000000040001000000041000000000000000000000040000000000000000000000000000000040000041000000000001000041000041040000040000000000040000000001000000000041000000000000000000001041000001040000040000000000000000000000001040000000000000 0x0,
packedInput 0x208208208 0xffffc0000000000000ffffc0000000000000000000000ffffc0000000000000ffffc0000 0x202008080202008080202008080202008080202008080202008080202008080202008080202008080 0x1000000000000000000000000000040000000000000000000000040000000000000000000000000000001041040041001040001041041001041000000000000000000000000000001040000001041040000000000000000041000000001040000000000041041040000001040000040000041001040000001040000000000 0x0,
packedInput 0x410410410 0x3ffff00000000000003ffff00000000000003ffff000000000000000000000000000000000000 0x400510014400510014400510014400510014400510014400510014400510014400510014400510014 0x40000000000041001000000000000001041040040000000000001001040040000000001041001001001001000001000000000041040040041001040000000000000000000000000000041040000000000000000000001041001000000000000000001041000040000000000041000000001040000000000000001041041040000001040000041040000000001041000001 0x0,
packedInput 0x820820820 0x3ffff000000000 0x854821520854821520854821520854821520854821520854821520854821520854821520854821520 0x1041040000000041040000040000000000041040000040000000000001041041040000000041041000040000000041040000000001040000041040000000000000041040000000000000001000000041001000000000000041000000000000000000000041040000000000000041041041040000000000000000000000001041041040000000000000000000000041041 0x0]
def rootsGeo : List St := ((enumerateSublists inpGeo).filter (okRoot 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x8a28e48e28a38e59659628a39649649659e79e8a228e5964967a289639659659a8a259e59e79e7a28a28a288629638e59238e49269e69a59689a69e39639259a59689a69e69a69a79a79e7a288e3926966a289669669e59a7a289a69e28a39a39259a49a79669a49669e89689689669e69e69e49669a79a69e69e69a7a27a269a7a269e79e89e7a249669e69e59a79669e8 13)).map (fun l => ⟨0, Nat.sub 0x8a28e48e28a38e59659628a39649649659e79e8a228e5964967a289639659659a8a259e59e79e7a28a28a288629638e59238e49269e69a59689a69e39639259a59689a69e69a69a79a79e7a288e3926966a289669669e59a7a289a69e28a39a39259a49a79669a49669e89689689669e69e69e49669a79a69e69e69a7a27a269a7a269e79e89e7a249669e69e59a79669e8 (sumC l), l⟩)

abbrev litGeo : List St := rootsFromMasks inpGeo 0x8a28e48e28a38e59659628a39649649659e79e8a228e5964967a289639659659a8a259e59e79e7a28a28a288629638e59238e49269e69a59689a69e39639259a59689a69e69a69a79a79e7a288e3926966a289669669e59a7a289a69e28a39a39259a49a79669a49669e89689689669e69e69e49669a79a69e69e69a7a27a269a7a269e79e89e7a249669e69e59a79669e8 [2015, 3039, 3551, 3807, 3935, 3999, 4015, 4063]
def domainsGeo : List (ℕ × ℕ) := [(0xe38e,5),
  (0x1c71c,6),
  (0x1d75d,7),
  (0x1f7df,8),
  (0x2cb2c,6),
  (0x2db6d,7),
  (0x2fbef,8),
  (0x34d34,6),
  (0x35d75,7),
  (0x38e38,6),
  (0x39e79,7),
  (0x3cf3c,8),
  (0x3df7d,9),
  (0x9809a6,5),
  (0x9c09e7,6),
  (0xb80bae,6),
  (0xd00d34,5),
  (0xd40d75,6),
  (0xf00f3c,6),
  (0x38e00e,6),
  (0x3cf00f,7),
  (0x596016,5),
  (0x71c01c,6),
  (0x75d01d,7),
  (0x79e01e,7),
  (0x9a6026,5),
  (0x9e7027,6),
  (0xaaa02a,5),
  (0xb2c02c,6),
  (0xb6d02d,7),
  (0xbae02e,7),
  (0xcb2032,6),
  (0xcf3033,7),
  (0xd34034,6),
  (0xd75035,7),
  (0xdb6036,7),
  (0xe38038,6),
  (0xe79039,7),
  (0xeba03a,7),
  (0xf3c03c,8),
  (0xf7d03d,9),
  (0x38e380,6),
  (0x3cf3c0,7),
  (0x596580,6),
  (0x5d75c0,7),
  (0x71c700,6),
  (0x79e780,7),
  (0x7df7c0,8),
  (0xb2cb00,5),
  (0xbefbc0,8),
  (0xd34d00,5),
  (0xdf7dc0,8),
  (0xe38e00,5),
  (0xebae80,6),
  (0xf3cf00,7),
  (0xfbef80,8),
  (0xffffc0,9),
  (0x38e38e,7),
  (0x71c71c,7),
  (0x75d75d,8),
  (0xaaaaaa,6),
  (0xb2cb2c,7),
  (0xbaebae,9),
  (0xd34d34,7),
  (0xd75d75,8),
  (0xdb6db6,9),
  (0xdf7df7,10),
  (0xe38e38,7),
  (0xf3cf3c,10),
  (0xf7df7d,11),
  (0xfbefbe,11),
  (0x34000d34,6),
  (0x35000d75,7),
  (0x3c000f3c,7),
  (0xe00e00e,5),
  (0x1a01a01a,5),
  (0x2c02c02c,6),
  (0x2d02d02d,7),
  (0x2f02f02f,8),
  (0x38038038,6),
  (0x39039039,7),
  (0x3b03b03b,8),
  (0x3c03c03c,7),
  (0x3e03e03e,8),
  (0x1a01a680,5),
  (0x38038e00,5),
  (0x1c01c71c,7),
  (0x1e01e79e,8),
  (0x38038e38,7),
  (0x3c03cf3c,9),
  (0x3d03df7d,10),
  (0x3e03efbe,10),
  (0x16580016,5),
  (0x26980026,5),
  (0x279c0027,6),
  (0x2eb8002e,6),
  (0x32c80032,6),
  (0x33cc0033,7),
  (0x34d00034,6),
  (0x35d40035,7),
  (0x36d80036,7),
  (0x3ae8003a,7),
  (0x3cf0003c,7),
  (0x16580580,6),
  (0x175c05c0,7),
  (0x1e780780,7),
  (0x34d00d00,5),
  (0x37dc0dc0,8),
  (0x3ef80f80,8),
  (0x34d00d34,7),
  (0x35d40d75,8),
  (0x36d80db6,9),
  (0x37dc0df7,10),
  (0x3cf00f3c,8),
  (0x3ef80fbe,10),
  (0xe38e000,6),
  (0xf3cf000,7),
  (0x1e79e000,7),
  (0x2cb2c000,5),
  (0x2fbef000,8),
  (0x3efbe000,8),
  (0xe38e00e,7),
  (0x1c71c01c,7),
  (0x2aaaa02a,6),
  (0x2cb2c02c,7),
  (0x2ebae02e,9),
  (0x3cf3c03c,9),
  (0x3df7d03d,10),
  (0x3efbe03e,10),
  (0x1e79e780,9),
  (0x1c71c71c,8),
  (0x1e79e79e,10),
  (0x2ebaebae,10),
  (0x34d34d34,8),
  (0x3cf3cf3c,11),
  (0x3efbefbe,12),
  (0xb00000b2c,5),
  (0x70001c700,5),
  (0xa80a8002a,5),
  (0xe00e00038,5),
  (0x380380380,5),
  (0x700700700,5),
  (0x38038038e,6),
  (0x70070071c,6),
  (0xa80a80aaa,6),
  (0xb00b00b2c,6),
  (0xb80b80bae,8),
  (0xe00e00e38,6),
  (0xf00f00f3c,8),
  (0x580596000,5),
  (0x70071c000,5),
  (0x70071c700,7),
  (0x78079e780,8),
  (0x38038e38e,8),
  (0x70071c71c,8),
  (0xb00b2cb2c,8),
  (0xb80baebae,10),
  (0xe00e38e38,8),
  (0xb2c00002c,5),
  (0xe38000038,5),
  (0xe38000e38,6),
  (0xf3c000f3c,8),
  (0xf7d000f7d,9),
  (0x71c01c71c,8),
  (0xe38038e38,8),
  (0xf3c03cf3c,10),
  (0xf7d03df7d,11),
  (0x38e380000,5),
  (0x596580000,5),
  (0x38e38000e,6),
  (0xaaaa8002a,6),
  (0xb2cb0002c,6),
  (0xbaeb8002e,8),
  (0xebae8003a,8),
  (0xefbec003b,9),
  (0xf3cf0003c,8),
  (0xf7df4003d,9),
  (0x79e780780,8),
  (0xf3cf00f3c,10),
  (0xf7df40f7d,11),
  (0xfbef80fbe,11),
  (0x79e79e000,8),
  (0x38e38e00e,8),
  (0x71c71c01c,8),
  (0xb2cb2c02c,8),
  (0xbaebae02e,10),
  (0xf3cf3c03c,10),
  (0xf7df7d03d,11),
  (0xfbefbe03e,11),
  (0x79e79e780,10),
  (0x71c71c71c,9),
  (0x75d75d75d,10),
  (0x79e79e79e,11),
  (0xbaebaebae,11)]
abbrev rejectGeo (k nu : ℕ) (s : St) : Bool := !noptF 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 k nu s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsGeo_eq : rootsGeo = litGeo := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inputGeo_valid : checkNode 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820 0x8a28e48e28a38e59659628a39649649659e79e8a228e5964967a289639659659a8a259e59e79e7a28a28a288629638e59238e49269e69a59689a69e39639259a59689a69e69a69a79a79e7a288e3926966a289669669e59a7a289a69e28a39a39259a49a79669a49669e89689689669e69e69e49669a79a69e69e69a7a27a269a7a269e79e89e7a249669e69e59a79669e8 13 domainsGeo inpGeo = true := by decide +kernel

lemma geoLanes182 : ∀ p ∈ domainsGeo.drop 182, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_15270993934_7 (ball_cons relabel_30541987868_7 (ball_cons sub_47 (ball_cons sub_77 (ball_cons sub_80 (ball_cons relabel_66537902141_10 (ball_cons sub_92 (ball_cons sub_76 (ball_cons sub_66 (ball_cons sub_83 (ball_cons sub_84 (ball_cons sub_85 (ball_nil))))))))))))

lemma geoLanes170 : ∀ p ∈ domainsGeo.drop 170, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_45812809770_5 (ball_cons relabel_47994372140_5 (ball_cons relabel_50175934510_7 (ball_cons relabel_63265308730_7 (ball_cons relabel_64356089915_8 (ball_cons relabel_65446871100_7 (ball_cons relabel_66537652285_8 (ball_cons relabel_32723437440_7 (ball_cons sub_79 (ball_cons sub_89 (ball_cons sub_91 (ball_cons relabel_32723558400_7 (geoLanes182))))))))))))

lemma geoLanes158 : ∀ p ∈ domainsGeo.drop 158, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_47982837804_4 (ball_cons relabel_61069066296_4 (ball_cons relabel_61069069880_5 (ball_cons sub_64 (ball_cons sub_81 (ball_cons sub_45 (ball_cons relabel_61069299256_7 (ball_cons relabel_65431392060_9 (ball_cons sub_88 (ball_cons relabel_15270936576_4 (ball_cons relabel_23997186048_4 (ball_cons relabel_15270936590_5 (geoLanes170))))))))))))

lemma geoLanes146 : ∀ p ∈ domainsGeo.drop 146, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_49404185518_7 (ball_cons relabel_60144225848_5 (ball_cons sub_63 (ball_cons relabel_23628177408_4 (ball_cons relabel_30072225792_4 (ball_cons relabel_30072227584_6 (ball_cons sub_60 (ball_cons relabel_15036113806_7 (ball_cons sub_44 (ball_cons relabel_47256357676_7 (ball_cons relabel_49404373934_9 (ball_cons relabel_60144455224_7 (geoLanes158))))))))))))

lemma geoLanes134 : ∀ p ∈ domainsGeo.drop 134, SubRefute p.1 (p.2-1) 1 :=
  ball_cons sub_71 (ball_cons sub_87 (ball_cons sub_15 (ball_cons relabel_30064887552_4 (ball_cons relabel_45108166698_4 (ball_cons relabel_60144222264_4 (ball_cons relabel_15036056448_4 (ball_cons relabel_30072112896_4 (ball_cons relabel_15036056462_5 (ball_cons relabel_30072112924_5 (ball_cons relabel_45108169386_5 (ball_cons sub_37 (geoLanes146))))))))))))

lemma geoLanes122 : ∀ p ∈ domainsGeo.drop 122, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_477216796_6 (ball_cons relabel_715825194_5 (ball_cons relabel_749912108_6 (ball_cons sub_55 (ball_cons relabel_1022607420_8 (ball_cons relabel_1039650877_9 (ball_cons sub_75 (ball_cons sub_54 (ball_cons sub_40 (ball_cons sub_69 (ball_cons sub_70 (ball_cons sub_41 (geoLanes134))))))))))))

lemma geoLanes110 : ∀ p ∈ domainsGeo.drop 110, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_903089525_7 (ball_cons sub_56 (ball_cons relabel_937168375_9 (ball_cons sub_58 (ball_cons sub_74 (ball_cons relabel_238608384_5 (ball_cons relabel_255651840_6 (ball_cons relabel_511303680_6 (ball_cons relabel_749912064_4 (ball_cons relabel_801042432_7 (ball_cons relabel_1056694272_7 (ball_cons relabel_238608398_6 (geoLanes122))))))))))))

lemma geoLanes98 : ∀ p ∈ domainsGeo.drop 98, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_886046772_5 (ball_cons relabel_903086133_6 (ball_cons relabel_920125494_6 (ball_cons relabel_988282938_6 (ball_cons relabel_1022361660_6 (ball_cons relabel_374867328_5 (ball_cons relabel_391906752_6 (ball_cons relabel_511182720_6 (ball_cons relabel_886050048_4 (ball_cons relabel_937168320_7 (ball_cons relabel_1056444288_7 (ball_cons relabel_886050100_6 (geoLanes110))))))))))))

lemma geoLanes86 : ∀ p ∈ domainsGeo.drop 86, SubRefute p.1 (p.2-1) 1 :=
  ball_cons sub_27 (ball_cons sub_53 (ball_cons relabel_939757112_6 (ball_cons sub_57 (ball_cons sub_72 (ball_cons sub_73 (ball_cons relabel_374865942_4 (ball_cons sub_10 (ball_cons relabel_664535079_5 (ball_cons sub_31 (ball_cons relabel_851968050_5 (ball_cons relabel_869007411_6 (geoLanes98))))))))))))

lemma geoLanes74 : ∀ p ∈ domainsGeo.drop 74, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_234938382_4 (ball_cons relabel_436314138_4 (ball_cons relabel_738377772_5 (ball_cons relabel_755159085_6 (ball_cons relabel_788721711_7 (ball_cons relabel_939753528_5 (ball_cons relabel_956534841_6 (ball_cons relabel_990097467_7 (ball_cons sub_35 (ball_cons sub_42 (ball_cons relabel_436315776_4 (ball_cons relabel_939757056_4 (geoLanes86))))))))))))

lemma geoLanes62 : ∀ p ∈ domainsGeo.drop 62, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_12250030_8 (ball_cons sub_21 (ball_cons relabel_14114165_7 (ball_cons relabel_14380470_8 (ball_cons relabel_14646775_9 (ball_cons relabel_14913080_6 (ball_cons sub_52 (ball_cons sub_67 (ball_cons sub_68 (ball_cons relabel_872418612_5 (ball_cons relabel_889195893_6 (ball_cons relabel_1006636860_6 (geoLanes74))))))))))))

lemma geoLanes50 : ∀ p ∈ domainsGeo.drop 50, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_13847808_4 (ball_cons relabel_14646720_7 (ball_cons relabel_14913024_4 (ball_cons relabel_15445632_5 (ball_cons sub_25 (ball_cons relabel_16510848_7 (ball_cons relabel_16777152_8 (ball_cons sub_17 (ball_cons sub_18 (ball_cons sub_49 (ball_cons relabel_11184810_5 (ball_cons relabel_11717420_6 (geoLanes62))))))))))))

lemma geoLanes38 : ∀ p ∈ domainsGeo.drop 38, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_15441978_6 (ball_cons relabel_15974460_7 (ball_cons relabel_16240701_8 (ball_cons relabel_3728256_5 (ball_cons relabel_3994560_6 (ball_cons relabel_5858688_5 (ball_cons relabel_6124992_6 (ball_cons sub_5 (ball_cons relabel_7989120_6 (ball_cons relabel_8255424_7 (ball_cons relabel_11717376_4 (ball_cons relabel_12516288_7 (geoLanes50))))))))))))

lemma geoLanes26 : ∀ p ∈ domainsGeo.drop 26, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_10383399_5 (ball_cons relabel_11182122_4 (ball_cons relabel_11714604_5 (ball_cons relabel_11980845_6 (ball_cons relabel_12247086_6 (ball_cons relabel_13312050_5 (ball_cons relabel_13578291_6 (ball_cons relabel_13844532_5 (ball_cons sub_22 (ball_cons relabel_14377014_6 (ball_cons relabel_14909496_5 (ball_cons relabel_15175737_6 (geoLanes38))))))))))))

lemma geoLanes14 : ∀ p ∈ domainsGeo.drop 14, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_10226151_5 (ball_cons relabel_12061614_5 (ball_cons relabel_13634868_4 (ball_cons relabel_13897077_5 (ball_cons relabel_15732540_5 (ball_cons relabel_3727374_5 (ball_cons relabel_3993615_6 (ball_cons relabel_5857302_4 (ball_cons relabel_7454748_5 (ball_cons relabel_7720989_6 (ball_cons relabel_7987230_6 (ball_cons relabel_10117158_4 (geoLanes26))))))))))))

lemma geoLanes2 : ∀ p ∈ domainsGeo.drop 2, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_120669_6 (ball_cons relabel_128991_7 (ball_cons relabel_183084_5 (ball_cons relabel_187245_6 (ball_cons relabel_195567_7 (ball_cons sub_2 (ball_cons relabel_220533_6 (ball_cons relabel_233016_5 (ball_cons relabel_237177_6 (ball_cons sub_16 (ball_cons sub_38 (ball_cons relabel_9963942_4 (geoLanes14))))))))))))

lemma geoLanes0 : ∀ p ∈ domainsGeo.drop 0, SubRefute p.1 (p.2-1) 1 :=
  ball_cons relabel_58254_4 (ball_cons sub_0 (geoLanes2))
namespace RootRestrictions

abbrev restrictionGuard : ℕ := 0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820

abbrev comparisonMask : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def mergeInputs (isOr : Bool) (x y : W) : W :=
  let combine := if isOr then Nat.lor else Nat.land
  let flatZero := if isOr then x.a &&& y.a else x.a ||| y.a
  packedInput (combine x.tt y.tt) (combine x.lo y.lo) (combine x.hi y.hi)
    flatZero (combine x.b y.b)

def negateInput (x : W) : W :=
  ⟨CELL_FULL ^^^ x.tt, comparisonMask ^^^ x.lo, comparisonMask ^^^ x.hi,
    x.hi &&& x.s1, x.s1, x.b, x.a, x.c⟩

def binaryState (initial : ℕ) (a b z : W) (retained : ℕ) (rest : List W) : St :=
  ⟨z.tt, initial + (a.c &&& b.c) - z.c - retained, z :: rest⟩

def unaryState (initial : ℕ) (a z : W) (retained : ℕ) (rest : List W) : St :=
  ⟨z.tt, initial - a.c - retained, z :: rest⟩

def input0 : W := inpGeo[0]'(by decide)
def input1 : W := inpGeo[1]'(by decide)
def input2 : W := inpGeo[2]'(by decide)
def input3 : W := inpGeo[3]'(by decide)
def input4 : W := inpGeo[4]'(by decide)
def input5 : W := inpGeo[5]'(by decide)
def input6 : W := inpGeo[6]'(by decide)
def input7 : W := inpGeo[7]'(by decide)
def input8 : W := inpGeo[8]'(by decide)
def input9 : W := inpGeo[9]'(by decide)
def input10 : W := inpGeo[10]'(by decide)
def input11 : W := inpGeo[11]'(by decide)
def wire12 : W := mergeInputs true input0 input1
def wire13 : W := mergeInputs true input0 input2
def wire14 : W := mergeInputs true input0 input3
def wire15 : W := mergeInputs true input1 input3
def wire16 : W := mergeInputs true input2 input3
def wire17 : W := mergeInputs true input0 input4
def wire18 : W := mergeInputs true input3 input4
def wire19 : W := mergeInputs true input0 input6
def wire20 : W := mergeInputs true input1 input6
def wire21 : W := mergeInputs true input2 input6
def wire22 : W := mergeInputs true input3 input6
def wire23 : W := mergeInputs true input4 input6
def wire24 : W := mergeInputs true input0 input7
def wire25 : W := mergeInputs true input1 input7
def wire26 : W := mergeInputs true input2 input7
def wire27 : W := mergeInputs true input4 input7
def wire28 : W := mergeInputs true input0 input8
def wire29 : W := mergeInputs true input1 input8
def wire30 : W := mergeInputs true input2 input8
def wire31 : W := mergeInputs true input3 input8
def wire32 : W := mergeInputs true input6 input8
def wire33 : W := mergeInputs true input7 input8
def wire34 : W := mergeInputs true input0 input9
def wire35 : W := mergeInputs true input1 input9
def wire36 : W := mergeInputs true input2 input9
def wire37 : W := mergeInputs true input3 input9
def wire38 : W := mergeInputs true input6 input9
def wire39 : W := mergeInputs true input7 input9
def wire40 : W := mergeInputs true input8 input9
def wire41 : W := mergeInputs true input0 input10
def wire42 : W := mergeInputs true input1 input10
def wire43 : W := mergeInputs true input2 input10
def wire44 : W := mergeInputs true input3 input10
def wire45 : W := mergeInputs true input7 input10
def wire46 : W := mergeInputs true input8 input10
def wire47 : W := mergeInputs true input9 input10
def wire48 : W := negateInput input11
def wire49 : W := mergeInputs true input0 input11
def wire50 : W := mergeInputs true input1 input11
def wire51 : W := mergeInputs true input2 input11
def wire52 : W := mergeInputs true input3 input11
def wire53 : W := mergeInputs true input4 input11
def wire54 : W := mergeInputs true input7 input11
def wire55 : W := mergeInputs true input8 input11
def wire56 : W := mergeInputs true input9 input11
def wire57 : W := negateInput input10
def wire58 : W := mergeInputs true input10 input11
def wire59 : W := negateInput input9
def wire60 : W := negateInput input8
def wire61 : W := mergeInputs true input0 input5
def wire62 : W := mergeInputs true input5 input11
def wire63 : W := negateInput input3
def wire64 : W := negateInput input0

def allowance0 : ℕ := 0x8218a28608208218a28a08208a18618618a28e38e08218a18628a28608628a28a38e18a18a28e38e38a28e28208a18a38a18618628e38e28a38e38e18a18628a28a38e38e28a28a28a28e38e48618628e38e48a28a28a28a29248a28a08208a18628a18a38e38e28a28e38a38a38e38e38e38e18628a28a28a28a28a28e38e38e39238e38e38e38e18628a28a28a28e38e4
def states0B : List St :=
  [binaryState allowance0 input0 input1 wire12 input0.c [input0, input2, input3, input4, input6, input7, input8, input9, input10],
   binaryState allowance0 input0 input2 wire13 input0.c [input0, input1, input3, input4, input6, input7, input8, input9, input10],
   binaryState allowance0 input0 input3 wire14 input0.c [input0, input1, input2, input4, input6, input7, input8, input9, input10],
   binaryState allowance0 input0 input4 wire17 input0.c [input0, input1, input2, input3, input6, input7, input8, input9, input10],
   binaryState allowance0 input0 input6 wire19 0 [input1, input2, input3, input4, input7, input8, input9, input10],
   binaryState allowance0 input0 input6 wire19 input0.c [input0, input1, input2, input3, input4, input7, input8, input9, input10],
   binaryState allowance0 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input6, input7, input9, input10],
   binaryState allowance0 input0 input8 wire28 (input0.c + input8.c) [input0, input8, input1, input2, input3, input4, input6, input7, input9, input10],
   binaryState allowance0 input0 input9 wire34 input0.c [input0, input1, input2, input3, input4, input6, input7, input8, input10],
   binaryState allowance0 input0 input9 wire34 (input0.c + input9.c) [input0, input9, input1, input2, input3, input4, input6, input7, input8, input10],
   binaryState allowance0 input1 input7 wire25 0 [input0, input2, input3, input4, input6, input8, input9, input10],
   binaryState allowance0 input1 input10 wire42 0 [input0, input2, input3, input4, input6, input7, input8, input9],
   binaryState allowance0 input2 input7 wire26 0 [input0, input1, input3, input4, input6, input8, input9, input10],
   binaryState allowance0 input2 input9 wire36 0 [input0, input1, input3, input4, input6, input7, input8, input10],
   binaryState allowance0 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input6, input7, input8, input10],
   binaryState allowance0 input3 input8 wire31 0 [input0, input1, input2, input4, input6, input7, input9, input10],
   binaryState allowance0 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input6, input7, input9, input10],
   binaryState allowance0 input4 input7 wire27 0 [input0, input1, input2, input3, input6, input8, input9, input10],
   binaryState allowance0 input6 input8 wire32 input8.c [input8, input0, input1, input2, input3, input4, input7, input9, input10],
   binaryState allowance0 input6 input9 wire38 input9.c [input9, input0, input1, input2, input3, input4, input7, input8, input10],
   binaryState allowance0 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input4, input6, input9, input10],
   binaryState allowance0 input7 input9 wire39 input9.c [input9, input0, input1, input2, input3, input4, input6, input8, input10],
   binaryState allowance0 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input10],
   binaryState allowance0 input8 input9 wire40 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input10],
   binaryState allowance0 input8 input9 wire40 (input8.c + input9.c) [input8, input9, input0, input1, input2, input3, input4, input6, input7, input10],
   binaryState allowance0 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input9],
   binaryState allowance0 input9 input10 wire47 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input8]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate0B : (((litGeo.drop 0).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states0B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked0B : (((litGeo.drop 0).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate0B]
  exact all_of_pieces states0B (rejectGeo 12 1) [1, 1, 1, 1, 1, 1, 4, 2, 3, 2, 1, 4, 5] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states0U : List St :=
  [unaryState allowance0 input0 wire64 0 [input1, input2, input3, input4, input6, input7, input8, input9, input10],
   unaryState allowance0 input8 wire60 0 [input0, input1, input2, input3, input4, input6, input7, input9, input10],
   unaryState allowance0 input9 wire59 0 [input0, input1, input2, input3, input4, input6, input7, input8, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate0U : (((litGeo.drop 0).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states0U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked0U : (((litGeo.drop 0).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate0U]
  exact all_of_pieces states0U (rejectGeo 12 0) [3] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot0 : ((litGeo.drop 0).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 0).take 1) (by decide +kernel) checked0B checked0U

def allowance1 : ℕ := 0x8608618208208628628608208618618628e38e28e08218618628a38618a18a18628a18a28e38a38a38a38a38208a28628618618a39228e28e48a38e18a18628a28a38a28a28a28a28a29249238618628a28e38a28a28a38e38e48a28a08208a18628a28e48a28e28a28e38a38e48a28a28a38e18628a28a28a28a38e39249228a28e38e38e39249218628a28a38e38a28a4
def states1B : List St :=
  [binaryState allowance1 input0 input7 wire24 0 [input1, input2, input3, input4, input6, input8, input9, input11],
   binaryState allowance1 input0 input8 wire28 0 [input1, input2, input3, input4, input6, input7, input9, input11],
   binaryState allowance1 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input6, input7, input9, input11],
   binaryState allowance1 input1 input7 wire25 0 [input0, input2, input3, input4, input6, input8, input9, input11],
   binaryState allowance1 input1 input11 wire50 0 [input0, input2, input3, input4, input6, input7, input8, input9],
   binaryState allowance1 input2 input6 wire21 0 [input0, input1, input3, input4, input7, input8, input9, input11],
   binaryState allowance1 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input6, input7, input8, input11],
   binaryState allowance1 input3 input6 wire22 0 [input0, input1, input2, input4, input7, input8, input9, input11],
   binaryState allowance1 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input6, input7, input9, input11],
   binaryState allowance1 input4 input6 wire23 0 [input0, input1, input2, input3, input7, input8, input9, input11],
   binaryState allowance1 input6 input8 wire32 input8.c [input8, input0, input1, input2, input3, input4, input7, input9, input11],
   binaryState allowance1 input6 input9 wire38 input9.c [input9, input0, input1, input2, input3, input4, input7, input8, input11],
   binaryState allowance1 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input4, input6, input9, input11],
   binaryState allowance1 input7 input9 wire39 input9.c [input9, input0, input1, input2, input3, input4, input6, input8, input11],
   binaryState allowance1 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input11],
   binaryState allowance1 input8 input9 wire40 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input11],
   binaryState allowance1 input8 input9 wire40 (input8.c + input9.c) [input8, input9, input0, input1, input2, input3, input4, input6, input7, input11],
   binaryState allowance1 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input9],
   binaryState allowance1 input9 input11 wire56 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input8]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate1B : (((litGeo.drop 1).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states1B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked1B : (((litGeo.drop 1).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate1B]
  exact all_of_pieces states1B (rejectGeo 12 1) [1, 1, 2, 2, 1, 1, 2, 3, 6] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states1U : List St :=
  [unaryState allowance1 input8 wire60 0 [input0, input1, input2, input3, input4, input6, input7, input9, input11],
   unaryState allowance1 input9 wire59 0 [input0, input1, input2, input3, input4, input6, input7, input8, input11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate1U : (((litGeo.drop 1).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states1U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked1U : (((litGeo.drop 1).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate1U]
  exact all_of_pieces states1U (rejectGeo 12 0) [2] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot1 : ((litGeo.drop 1).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 1).take 1) (by decide +kernel) checked1B checked1U

def allowance2 : ℕ := 0x8208618208208218618608208618618618a28a38a08218618628a28608618618628e18a18a28a28a28a28a28208e18628618618628e28a28a38a28a18a28a38e28e48a38e28a38e38e38e49248618628a28e38a28a28a28a28e38a38e08208a28a38e18a38a28a28a28e38e48a38a28a38e28a18628a28e38e38e28a28e49228a29228a39248e49218628a38e28a28a28a3
def states2B : List St :=
  [binaryState allowance2 input0 input6 wire19 0 [input1, input2, input3, input4, input7, input8, input10, input11],
   binaryState allowance2 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input6, input7, input10, input11],
   binaryState allowance2 input1 input6 wire20 0 [input0, input2, input3, input4, input7, input8, input10, input11],
   binaryState allowance2 input2 input7 wire26 0 [input0, input1, input3, input4, input6, input8, input10, input11],
   binaryState allowance2 input2 input11 wire51 0 [input0, input1, input3, input4, input6, input7, input8, input10],
   binaryState allowance2 input3 input6 wire22 0 [input0, input1, input2, input4, input7, input8, input10, input11],
   binaryState allowance2 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input6, input7, input10, input11],
   binaryState allowance2 input4 input6 wire23 0 [input0, input1, input2, input3, input7, input8, input10, input11],
   binaryState allowance2 input6 input8 wire32 input8.c [input8, input0, input1, input2, input3, input4, input7, input10, input11],
   binaryState allowance2 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input4, input6, input10, input11],
   binaryState allowance2 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input11],
   binaryState allowance2 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate2B : (((litGeo.drop 2).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states2B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked2B : (((litGeo.drop 2).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate2B]
  exact all_of_pieces states2B (rejectGeo 12 1) [2, 6, 4] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states2U : List St :=
  [unaryState allowance2 input8 wire60 0 [input0, input1, input2, input3, input4, input6, input7, input10, input11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate2U : (((litGeo.drop 2).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states2U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked2U : (((litGeo.drop 2).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate2U]
  exact all_of_pieces states2U (rejectGeo 12 0) [1] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot2 : ((litGeo.drop 2).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 2).take 1) (by decide +kernel) checked2B checked2U

def allowance3 : ℕ := 0x8208618208208218618608208618628a18a38a28a08228618638e28a08618618628a18e18a38a28a28e38a28208a18628618618629228a28a38a28a18a18628a28a38a28a28e28a28e38e38e38618638a29248a28e38e28a29238a28a08208e18628a18a48a28a28a29248a38a38a28a28a28a18638e38a28a38e28a29238e28a28e28a38e38e38e18638e28a28a28a28a3
def states3B : List St :=
  [binaryState allowance3 input0 input7 wire24 0 [input1, input2, input3, input4, input6, input9, input10, input11],
   binaryState allowance3 input0 input10 wire41 0 [input1, input2, input3, input4, input6, input7, input9, input11],
   binaryState allowance3 input1 input6 wire20 0 [input0, input2, input3, input4, input7, input9, input10, input11],
   binaryState allowance3 input2 input6 wire21 0 [input0, input1, input3, input4, input7, input9, input10, input11],
   binaryState allowance3 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input6, input7, input10, input11],
   binaryState allowance3 input3 input11 wire52 0 [input0, input1, input2, input4, input6, input7, input9, input10],
   binaryState allowance3 input4 input6 wire23 0 [input0, input1, input2, input3, input7, input9, input10, input11],
   binaryState allowance3 input6 input9 wire38 input9.c [input9, input0, input1, input2, input3, input4, input7, input10, input11],
   binaryState allowance3 input7 input9 wire39 input9.c [input9, input0, input1, input2, input3, input4, input6, input10, input11],
   binaryState allowance3 input9 input10 wire47 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input11],
   binaryState allowance3 input9 input11 wire56 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate3B : (((litGeo.drop 3).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states3B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked3B : (((litGeo.drop 3).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate3B]
  exact all_of_pieces states3B (rejectGeo 12 1) [1, 3, 3, 4] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states3U : List St :=
  [unaryState allowance3 input9 wire59 0 [input0, input1, input2, input3, input4, input6, input7, input10, input11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate3U : (((litGeo.drop 3).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states3U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked3U : (((litGeo.drop 3).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate3U]
  exact all_of_pieces states3U (rejectGeo 12 0) [1] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot3 : ((litGeo.drop 3).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 3).take 1) (by decide +kernel) checked3B checked3U

def allowance4 : ℕ := 0x8208a28208618228a18608618628a18618e28a28a18628a28a38e38a08a28618a38a28e18e28e28e28e28e38218e18638618a28638e38a28a48a28a18e18638e28a48a28a38a28e38a28e38e38628a38a39238a38a38e28e38e38e38e08618e18638e18e38e38a28a38e48a48a48a28e28a28a28a28e38a38e28a28e38e38e28e38e28a49248e38e28a38e38e28e38a38e3
def states4B : List St :=
  [binaryState allowance4 input0 input3 wire14 input3.c [input3, input1, input2, input4, input6, input8, input9, input10, input11],
   binaryState allowance4 input0 input8 wire28 0 [input1, input2, input3, input4, input6, input9, input10, input11],
   binaryState allowance4 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input6, input9, input10, input11],
   binaryState allowance4 input0 input10 wire41 0 [input1, input2, input3, input4, input6, input8, input9, input11],
   binaryState allowance4 input1 input3 wire15 input3.c [input3, input0, input2, input4, input6, input8, input9, input10, input11],
   binaryState allowance4 input1 input10 wire42 0 [input0, input2, input3, input4, input6, input8, input9, input11],
   binaryState allowance4 input1 input11 wire50 0 [input0, input2, input3, input4, input6, input8, input9, input10],
   binaryState allowance4 input2 input3 wire16 input3.c [input3, input0, input1, input4, input6, input8, input9, input10, input11],
   binaryState allowance4 input2 input9 wire36 0 [input0, input1, input3, input4, input6, input8, input10, input11],
   binaryState allowance4 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input6, input8, input10, input11],
   binaryState allowance4 input2 input11 wire51 0 [input0, input1, input3, input4, input6, input8, input9, input10],
   binaryState allowance4 input3 input4 wire18 input3.c [input3, input0, input1, input2, input6, input8, input9, input10, input11],
   binaryState allowance4 input3 input6 wire22 0 [input0, input1, input2, input4, input8, input9, input10, input11],
   binaryState allowance4 input3 input6 wire22 input3.c [input3, input0, input1, input2, input4, input8, input9, input10, input11],
   binaryState allowance4 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input6, input9, input10, input11],
   binaryState allowance4 input3 input8 wire31 (input3.c + input8.c) [input3, input8, input0, input1, input2, input4, input6, input9, input10, input11],
   binaryState allowance4 input3 input9 wire37 input3.c [input3, input0, input1, input2, input4, input6, input8, input10, input11],
   binaryState allowance4 input3 input9 wire37 (input3.c + input9.c) [input3, input9, input0, input1, input2, input4, input6, input8, input10, input11],
   binaryState allowance4 input3 input10 wire44 input3.c [input3, input0, input1, input2, input4, input6, input8, input9, input11],
   binaryState allowance4 input4 input11 wire53 0 [input0, input1, input2, input3, input6, input8, input9, input10],
   binaryState allowance4 input6 input8 wire32 input8.c [input8, input0, input1, input2, input3, input4, input9, input10, input11],
   binaryState allowance4 input6 input9 wire38 input9.c [input9, input0, input1, input2, input3, input4, input8, input10, input11],
   binaryState allowance4 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input4, input6, input10, input11],
   binaryState allowance4 input8 input9 wire40 input9.c [input9, input0, input1, input2, input3, input4, input6, input10, input11],
   binaryState allowance4 input8 input9 wire40 (input8.c + input9.c) [input8, input9, input0, input1, input2, input3, input4, input6, input10, input11],
   binaryState allowance4 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input4, input6, input9, input11],
   binaryState allowance4 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input4, input6, input9, input10],
   binaryState allowance4 input9 input10 wire47 input9.c [input9, input0, input1, input2, input3, input4, input6, input8, input11],
   binaryState allowance4 input9 input11 wire56 input9.c [input9, input0, input1, input2, input3, input4, input6, input8, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate4B : (((litGeo.drop 4).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states4B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked4B : (((litGeo.drop 4).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate4B]
  exact all_of_pieces states4B (rejectGeo 12 1) [1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 2, 3, 2] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states4U : List St :=
  [unaryState allowance4 input3 wire63 0 [input0, input1, input2, input4, input6, input8, input9, input10, input11],
   unaryState allowance4 input8 wire60 0 [input0, input1, input2, input3, input4, input6, input9, input10, input11],
   unaryState allowance4 input9 wire59 0 [input0, input1, input2, input3, input4, input6, input8, input10, input11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate4U : (((litGeo.drop 4).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states4U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked4U : (((litGeo.drop 4).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate4U]
  exact all_of_pieces states4U (rejectGeo 12 0) [3] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot4 : ((litGeo.drop 4).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 4).take 1) (by decide +kernel) checked4B checked4U

def allowance5 : ℕ := 0x8618628618218628a28a18218a18a18a28e38e38e08628a18a38e38a18a28a28a38e28e28e38e38e38e38e38618e28a38a28628a39238e38a48e28e28e18a28e38a48e28e38e38a38a39239248a18a38e39248e38a28e28a39248e28e18218e18a28e28e48a38e28e39248a48a48a38e28e28e18a38a38e28e28e38a39239238a39228e48e49239218a28e28e28a38a28e4
def states5B : List St :=
  [binaryState allowance5 input0 input1 wire12 input0.c [input0, input2, input3, input4, input7, input8, input9, input10, input11],
   binaryState allowance5 input0 input2 wire13 input0.c [input0, input1, input3, input4, input7, input8, input9, input10, input11],
   binaryState allowance5 input0 input3 wire14 input0.c [input0, input1, input2, input4, input7, input8, input9, input10, input11],
   binaryState allowance5 input0 input4 wire17 input0.c [input0, input1, input2, input3, input7, input8, input9, input10, input11],
   binaryState allowance5 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input7, input9, input10, input11],
   binaryState allowance5 input0 input8 wire28 (input0.c + input8.c) [input0, input8, input1, input2, input3, input4, input7, input9, input10, input11],
   binaryState allowance5 input0 input9 wire34 input0.c [input0, input1, input2, input3, input4, input7, input8, input10, input11],
   binaryState allowance5 input0 input9 wire34 (input0.c + input9.c) [input0, input9, input1, input2, input3, input4, input7, input8, input10, input11],
   binaryState allowance5 input0 input10 wire41 input10.c [input10, input1, input2, input3, input4, input7, input8, input9, input11],
   binaryState allowance5 input0 input10 wire41 (input0.c + input10.c) [input0, input10, input1, input2, input3, input4, input7, input8, input9, input11],
   binaryState allowance5 input0 input11 wire49 input0.c [input0, input1, input2, input3, input4, input7, input8, input9, input10],
   binaryState allowance5 input1 input10 wire42 input10.c [input10, input0, input2, input3, input4, input7, input8, input9, input11],
   binaryState allowance5 input1 input11 wire50 input11.c [input11, input0, input2, input3, input4, input7, input8, input9, input10],
   binaryState allowance5 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input7, input8, input10, input11],
   binaryState allowance5 input2 input11 wire51 input11.c [input11, input0, input1, input3, input4, input7, input8, input9, input10],
   binaryState allowance5 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input7, input9, input10, input11],
   binaryState allowance5 input3 input11 wire52 input11.c [input11, input0, input1, input2, input4, input7, input8, input9, input10],
   binaryState allowance5 input4 input11 wire53 input11.c [input11, input0, input1, input2, input3, input7, input8, input9, input10],
   binaryState allowance5 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input4, input9, input10, input11],
   binaryState allowance5 input7 input9 wire39 input9.c [input9, input0, input1, input2, input3, input4, input8, input10, input11],
   binaryState allowance5 input7 input10 wire45 input10.c [input10, input0, input1, input2, input3, input4, input8, input9, input11],
   binaryState allowance5 input7 input11 wire54 input11.c [input11, input0, input1, input2, input3, input4, input8, input9, input10],
   binaryState allowance5 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input4, input7, input10, input11],
   binaryState allowance5 input8 input9 wire40 input9.c [input9, input0, input1, input2, input3, input4, input7, input10, input11],
   binaryState allowance5 input8 input9 wire40 (input8.c + input9.c) [input8, input9, input0, input1, input2, input3, input4, input7, input10, input11],
   binaryState allowance5 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input4, input7, input9, input11],
   binaryState allowance5 input8 input10 wire46 input10.c [input10, input0, input1, input2, input3, input4, input7, input9, input11],
   binaryState allowance5 input8 input10 wire46 (input8.c + input10.c) [input8, input10, input0, input1, input2, input3, input4, input7, input9, input11],
   binaryState allowance5 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input4, input7, input9, input10],
   binaryState allowance5 input8 input11 wire55 input11.c [input11, input0, input1, input2, input3, input4, input7, input9, input10],
   binaryState allowance5 input8 input11 wire55 (input8.c + input11.c) [input8, input11, input0, input1, input2, input3, input4, input7, input9, input10],
   binaryState allowance5 input9 input10 wire47 input9.c [input9, input0, input1, input2, input3, input4, input7, input8, input11],
   binaryState allowance5 input9 input10 wire47 input10.c [input10, input0, input1, input2, input3, input4, input7, input8, input11],
   binaryState allowance5 input9 input10 wire47 (input9.c + input10.c) [input9, input10, input0, input1, input2, input3, input4, input7, input8, input11],
   binaryState allowance5 input9 input11 wire56 input9.c [input9, input0, input1, input2, input3, input4, input7, input8, input10],
   binaryState allowance5 input9 input11 wire56 input11.c [input11, input0, input1, input2, input3, input4, input7, input8, input10],
   binaryState allowance5 input9 input11 wire56 (input9.c + input11.c) [input9, input11, input0, input1, input2, input3, input4, input7, input8, input10],
   binaryState allowance5 input10 input11 wire58 input10.c [input10, input0, input1, input2, input3, input4, input7, input8, input9],
   binaryState allowance5 input10 input11 wire58 input11.c [input11, input0, input1, input2, input3, input4, input7, input8, input9],
   binaryState allowance5 input10 input11 wire58 (input10.c + input11.c) [input10, input11, input0, input1, input2, input3, input4, input7, input8, input9]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate5B : (((litGeo.drop 5).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states5B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked5B : (((litGeo.drop 5).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate5B]
  exact all_of_pieces states5B (rejectGeo 12 1) [2, 2, 1, 3, 1, 3, 1, 1, 1, 1, 2, 1, 1, 1, 3, 5, 6, 5] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states5U : List St :=
  [unaryState allowance5 input0 wire64 0 [input1, input2, input3, input4, input7, input8, input9, input10, input11],
   unaryState allowance5 input8 wire60 0 [input0, input1, input2, input3, input4, input7, input9, input10, input11],
   unaryState allowance5 input9 wire59 0 [input0, input1, input2, input3, input4, input7, input8, input10, input11],
   unaryState allowance5 input10 wire57 0 [input0, input1, input2, input3, input4, input7, input8, input9, input11],
   unaryState allowance5 input11 wire48 0 [input0, input1, input2, input3, input4, input7, input8, input9, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate5U : (((litGeo.drop 5).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states5U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked5U : (((litGeo.drop 5).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate5U]
  exact all_of_pieces states5U (rejectGeo 12 0) [5] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot5 : ((litGeo.drop 5).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 5).take 1) (by decide +kernel) checked5B checked5U

def allowance6 : ℕ := 0x8618628618218628a28a18218a18a18a28e38e38e08628a18a38e38e28e38e38e49239239249249249249248208a18628618218628e28a28638a18a18a08618a28638a18a28a28628628e28e38608628a28e38a28618a18628e38a18a18218e18a28e28e48a38e28e39248a48a48a38e28e28e18a38a38e28e28e38a39239238a39228e48e49239218a28e28e28a38a28e4
def states6B : List St :=
  [binaryState allowance6 input0 input1 wire12 input0.c [input0, input2, input3, input5, input7, input8, input9, input10, input11],
   binaryState allowance6 input0 input2 wire13 input0.c [input0, input1, input3, input5, input7, input8, input9, input10, input11],
   binaryState allowance6 input0 input3 wire14 input0.c [input0, input1, input2, input5, input7, input8, input9, input10, input11],
   binaryState allowance6 input0 input5 wire61 input0.c [input0, input1, input2, input3, input7, input8, input9, input10, input11],
   binaryState allowance6 input0 input8 wire28 (input0.c + input8.c) [input0, input8, input1, input2, input3, input5, input7, input9, input10, input11],
   binaryState allowance6 input0 input9 wire34 0 [input1, input2, input3, input5, input7, input8, input10, input11],
   binaryState allowance6 input0 input9 wire34 input0.c [input0, input1, input2, input3, input5, input7, input8, input10, input11],
   binaryState allowance6 input0 input11 wire49 input0.c [input0, input1, input2, input3, input5, input7, input8, input9, input10],
   binaryState allowance6 input1 input8 wire29 0 [input0, input2, input3, input5, input7, input9, input10, input11],
   binaryState allowance6 input1 input8 wire29 input8.c [input8, input0, input2, input3, input5, input7, input9, input10, input11],
   binaryState allowance6 input1 input9 wire35 0 [input0, input2, input3, input5, input7, input8, input10, input11],
   binaryState allowance6 input1 input11 wire50 input11.c [input11, input0, input2, input3, input5, input7, input8, input9, input10],
   binaryState allowance6 input2 input8 wire30 0 [input0, input1, input3, input5, input7, input9, input10, input11],
   binaryState allowance6 input2 input8 wire30 input8.c [input8, input0, input1, input3, input5, input7, input9, input10, input11],
   binaryState allowance6 input2 input10 wire43 0 [input0, input1, input3, input5, input7, input8, input9, input11],
   binaryState allowance6 input2 input10 wire43 input10.c [input10, input0, input1, input3, input5, input7, input8, input9, input11],
   binaryState allowance6 input2 input11 wire51 input11.c [input11, input0, input1, input3, input5, input7, input8, input9, input10],
   binaryState allowance6 input3 input9 wire37 0 [input0, input1, input2, input5, input7, input8, input10, input11],
   binaryState allowance6 input3 input10 wire44 0 [input0, input1, input2, input5, input7, input8, input9, input11],
   binaryState allowance6 input3 input10 wire44 input10.c [input10, input0, input1, input2, input5, input7, input8, input9, input11],
   binaryState allowance6 input3 input11 wire52 input11.c [input11, input0, input1, input2, input5, input7, input8, input9, input10],
   binaryState allowance6 input5 input11 wire62 input11.c [input11, input0, input1, input2, input3, input7, input8, input9, input10],
   binaryState allowance6 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input5, input9, input10, input11],
   binaryState allowance6 input7 input10 wire45 input10.c [input10, input0, input1, input2, input3, input5, input8, input9, input11],
   binaryState allowance6 input7 input11 wire54 input11.c [input11, input0, input1, input2, input3, input5, input8, input9, input10],
   binaryState allowance6 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input5, input7, input10, input11],
   binaryState allowance6 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input5, input7, input9, input11],
   binaryState allowance6 input8 input10 wire46 input10.c [input10, input0, input1, input2, input3, input5, input7, input9, input11],
   binaryState allowance6 input8 input10 wire46 (input8.c + input10.c) [input8, input10, input0, input1, input2, input3, input5, input7, input9, input11],
   binaryState allowance6 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input5, input7, input9, input10],
   binaryState allowance6 input8 input11 wire55 input11.c [input11, input0, input1, input2, input3, input5, input7, input9, input10],
   binaryState allowance6 input8 input11 wire55 (input8.c + input11.c) [input8, input11, input0, input1, input2, input3, input5, input7, input9, input10],
   binaryState allowance6 input9 input10 wire47 input10.c [input10, input0, input1, input2, input3, input5, input7, input8, input11],
   binaryState allowance6 input9 input11 wire56 input11.c [input11, input0, input1, input2, input3, input5, input7, input8, input10],
   binaryState allowance6 input10 input11 wire58 input10.c [input10, input0, input1, input2, input3, input5, input7, input8, input9],
   binaryState allowance6 input10 input11 wire58 input11.c [input11, input0, input1, input2, input3, input5, input7, input8, input9]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate6B : (((litGeo.drop 6).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states6B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked6B : (((litGeo.drop 6).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate6B]
  exact all_of_pieces states6B (rejectGeo 12 1) [1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 3, 1, 2, 1, 7, 3] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states6U : List St :=
  [unaryState allowance6 input0 wire64 0 [input1, input2, input3, input5, input7, input8, input9, input10, input11],
   unaryState allowance6 input8 wire60 0 [input0, input1, input2, input3, input5, input7, input9, input10, input11],
   unaryState allowance6 input10 wire57 0 [input0, input1, input2, input3, input5, input7, input8, input9, input11],
   unaryState allowance6 input11 wire48 0 [input0, input1, input2, input3, input5, input7, input8, input9, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate6U : (((litGeo.drop 6).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states6U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked6U : (((litGeo.drop 6).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate6U]
  exact all_of_pieces states6U (rejectGeo 12 0) [4] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot6 : ((litGeo.drop 6).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 6).take 1) (by decide +kernel) checked6B checked6U

def allowance7 : ℕ := 0x8208618208208218618608208618618618a28a28a08218618628a28608618618628a18a18a28a28a28a28a28208a18628618618628e28a28a38a28a18a18628a28a38a28a28a28a28a28e38e38618628a28e38a28a28a28a28e38a28a08208a18628a18a38a28a28a28e38a38a38a28a28a28a18628a28a28a28a28a28e38e28a28e28a38e38e38e18628a28a28a28a28a3
def states7B : List St :=
  [binaryState allowance7 input0 input6 wire19 0 [input1, input2, input3, input4, input7, input8, input9, input10, input11],
   binaryState allowance7 input0 input7 wire24 0 [input1, input2, input3, input4, input6, input8, input9, input10, input11],
   binaryState allowance7 input0 input8 wire28 0 [input1, input2, input3, input4, input6, input7, input9, input10, input11],
   binaryState allowance7 input0 input8 wire28 input8.c [input8, input1, input2, input3, input4, input6, input7, input9, input10, input11],
   binaryState allowance7 input0 input10 wire41 0 [input1, input2, input3, input4, input6, input7, input8, input9, input11],
   binaryState allowance7 input1 input6 wire20 0 [input0, input2, input3, input4, input7, input8, input9, input10, input11],
   binaryState allowance7 input1 input7 wire25 0 [input0, input2, input3, input4, input6, input8, input9, input10, input11],
   binaryState allowance7 input1 input10 wire42 0 [input0, input2, input3, input4, input6, input7, input8, input9, input11],
   binaryState allowance7 input1 input11 wire50 0 [input0, input2, input3, input4, input6, input7, input8, input9, input10],
   binaryState allowance7 input2 input6 wire21 0 [input0, input1, input3, input4, input7, input8, input9, input10, input11],
   binaryState allowance7 input2 input7 wire26 0 [input0, input1, input3, input4, input6, input8, input9, input10, input11],
   binaryState allowance7 input2 input9 wire36 0 [input0, input1, input3, input4, input6, input7, input8, input10, input11],
   binaryState allowance7 input2 input9 wire36 input9.c [input9, input0, input1, input3, input4, input6, input7, input8, input10, input11],
   binaryState allowance7 input2 input11 wire51 0 [input0, input1, input3, input4, input6, input7, input8, input9, input10],
   binaryState allowance7 input3 input6 wire22 0 [input0, input1, input2, input4, input7, input8, input9, input10, input11],
   binaryState allowance7 input3 input8 wire31 0 [input0, input1, input2, input4, input6, input7, input9, input10, input11],
   binaryState allowance7 input3 input8 wire31 input8.c [input8, input0, input1, input2, input4, input6, input7, input9, input10, input11],
   binaryState allowance7 input3 input11 wire52 0 [input0, input1, input2, input4, input6, input7, input8, input9, input10],
   binaryState allowance7 input4 input6 wire23 0 [input0, input1, input2, input3, input7, input8, input9, input10, input11],
   binaryState allowance7 input4 input7 wire27 0 [input0, input1, input2, input3, input6, input8, input9, input10, input11],
   binaryState allowance7 input4 input11 wire53 0 [input0, input1, input2, input3, input6, input7, input8, input9, input10],
   binaryState allowance7 input6 input8 wire32 input8.c [input8, input0, input1, input2, input3, input4, input7, input9, input10, input11],
   binaryState allowance7 input6 input9 wire38 input9.c [input9, input0, input1, input2, input3, input4, input7, input8, input10, input11],
   binaryState allowance7 input7 input8 wire33 input8.c [input8, input0, input1, input2, input3, input4, input6, input9, input10, input11],
   binaryState allowance7 input7 input9 wire39 input9.c [input9, input0, input1, input2, input3, input4, input6, input8, input10, input11],
   binaryState allowance7 input8 input9 wire40 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input10, input11],
   binaryState allowance7 input8 input9 wire40 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input10, input11],
   binaryState allowance7 input8 input9 wire40 (input8.c + input9.c) [input8, input9, input0, input1, input2, input3, input4, input6, input7, input10, input11],
   binaryState allowance7 input8 input10 wire46 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input9, input11],
   binaryState allowance7 input8 input11 wire55 input8.c [input8, input0, input1, input2, input3, input4, input6, input7, input9, input10],
   binaryState allowance7 input9 input10 wire47 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input8, input11],
   binaryState allowance7 input9 input11 wire56 input9.c [input9, input0, input1, input2, input3, input4, input6, input7, input8, input10]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate7B : (((litGeo.drop 7).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states7B := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked7B : (((litGeo.drop 7).take 1).flatMap (kidsLB 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 1) = true := by
  rw [enumerate7B]
  exact all_of_pieces states7B (rejectGeo 12 1) [1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 1, 7] ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
def states7U : List St :=
  [unaryState allowance7 input8 wire60 0 [input0, input1, input2, input3, input4, input6, input7, input9, input10, input11],
   unaryState allowance7 input9 wire59 0 [input0, input1, input2, input3, input4, input6, input7, input8, input10, input11]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma enumerate7U : (((litGeo.drop 7).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)) = states7U := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checked7U : (((litGeo.drop 7).take 1).flatMap (kidsLU 68719476735 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 12)).all (rejectGeo 12 0) = true := by
  rw [enumerate7U]
  exact all_of_pieces states7U (rejectGeo 12 0) [2] ⟨by decide +kernel, by simp only [PieceProofs] <;> decide +kernel⟩
lemma checkedRoot7 : ((litGeo.drop 7).take 1).all (rejectGeo 13 1) = true :=
  expand_refute 68719476735 1567445865 67152030870 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff restrictionGuard 10 1 ((litGeo.drop 7).take 1) (by decide +kernel) checked7B checked7U

end RootRestrictions

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute CELL_FULL 13 1 := by
  apply prove_submat inputGeo_valid geoLanes0
  change rootsGeo.all (rejectGeo 13 1) = true
  rw [rootsGeo_eq]
  exact all_of_pieces litGeo (rejectGeo 13 1) [1, 1, 1, 1, 1, 1, 1, 1] ⟨RootRestrictions.checkedRoot0, RootRestrictions.checkedRoot1, RootRestrictions.checkedRoot2, RootRestrictions.checkedRoot3, RootRestrictions.checkedRoot4, RootRestrictions.checkedRoot5, RootRestrictions.checkedRoot6, RootRestrictions.checkedRoot7, by simp only [PieceProofs] <;> decide +kernel⟩

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (oneNot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1567445865 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) oneNot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124683__k14.Foudress

namespace PEqualNP.Outside.V_meta_124683__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩,
      ⟨GateOp.or, [12, 8]⟩,
      ⟨GateOp.or, [0, 9]⟩,
      ⟨GateOp.or, [14, 3]⟩,
      ⟨GateOp.and, [15, 13]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.or, [17, 1]⟩,
      ⟨GateOp.or, [16, 10]⟩,
      ⟨GateOp.and, [19, 18]⟩,
      ⟨GateOp.or, [20, 5]⟩,
      ⟨GateOp.not, [21]⟩,
      ⟨GateOp.or, [19, 17]⟩,
      ⟨GateOp.and, [23, 22]⟩,
      ⟨GateOp.or, [24, 6]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

end PEqualNP.Outside.V_meta_124683__k14.Wit

open PEqualNP.Outside.V_meta_124683__k14.Wit in
theorem PEqualNP.Outside.V_meta_124683__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1567445865 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1567445865 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, by decide +kernel, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  have oneNot : PEqualNP.Outside.V_meta_124683__k14.Foudress.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124683__k14.Foudress.uCount PEqualNP.NotBracket.notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases g.op <;> simp [PEqualNP.Outside.V_meta_124683__k14.Foudress.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124683__k14.Foudress.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) oneNot hr
