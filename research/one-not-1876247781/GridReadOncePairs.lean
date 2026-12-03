import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# Two-element minimal inputs of read-once monotone formulas

For a formula built from AND and OR in which each variable occurs at most once,
the two-element minimal satisfying inputs have the rectangle closure proved below.
A missing fourth corner gives a local obstruction on any input alphabet.
-/

namespace PEqualNP.ReadOncePairs

variable {V : Type*} [DecidableEq V]

/-- A monotone binary formula with distinct leaves, indexed by its set of variables. -/
inductive Formula (V : Type*) [DecidableEq V] : Finset V → Type _
  | var (v : V) : Formula V {v}
  | meet {l r : Finset V} : Formula V l → Formula V r → Disjoint l r → Formula V (l ∪ r)
  | join {l r : Finset V} : Formula V l → Formula V r → Disjoint l r → Formula V (l ∪ r)

/-- Variables in the finite input set are true. All other variables are false. -/
def Formula.eval {s : Finset V} (f : Formula V s) (input : Finset V) : Bool :=
  match f with
  | .var v => decide (v ∈ input)
  | .meet left right _ => left.eval input && right.eval input
  | .join left right _ => left.eval input || right.eval input

/-- The pair satisfies the formula and neither singleton does. -/
def MinimalPair {s : Finset V} (f : Formula V s) (a b : V) : Prop :=
  f.eval {a, b} = true ∧ f.eval {a} = false ∧ f.eval {b} = false

private theorem eval_empty {s : Finset V} (f : Formula V s) : f.eval ∅ = false := by
  induction f <;> simp_all [Formula.eval]

private theorem eval_congr {s : Finset V} (f : Formula V s) {x y : Finset V}
    (agree : ∀ a ∈ s, a ∈ x ↔ a ∈ y) : f.eval x = f.eval y := by
  induction f with
  | var v => simp [Formula.eval, agree v (by simp)]
  | meet left right hd ihl ihr =>
    exact congrArg₂ (· && ·) (ihl (fun a ha => agree a (Finset.mem_union_left _ ha)))
      (ihr (fun a ha => agree a (Finset.mem_union_right _ ha)))
  | join left right hd ihl ihr =>
    exact congrArg₂ (· || ·) (ihl (fun a ha => agree a (Finset.mem_union_left _ ha)))
      (ihr (fun a ha => agree a (Finset.mem_union_right _ ha)))

private theorem single_mem {s : Finset V} {f : Formula V s} {a : V}
    (h : f.eval {a} = true) : a ∈ s := by
  by_contra ha
  have eq : f.eval {a} = f.eval ∅ := eval_congr f (by
    intro v hv
    simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
    exact fun e => ha (e ▸ hv))
  simp [eq, eval_empty] at h

private theorem eval_omit {s : Finset V} (f : Formula V s) (a : V) {b : V} (hb : b ∉ s) :
    f.eval {a, b} = f.eval {a} := by
  apply eval_congr
  intro v hv
  have ne : v ≠ b := fun e => hb (e ▸ hv)
  simp [ne]

private theorem pair_mem {s : Finset V} {f : Formula V s} {a b : V}
    (h : MinimalPair f a b) : a ∈ s ∧ b ∈ s := by
  constructor
  · by_contra ha
    have eq : f.eval {a, b} = f.eval {b} := by
      rw [Finset.pair_comm]; exact eval_omit f b ha
    simpa [eq, h.2.2] using h.1
  · by_contra hb
    simpa [eval_omit f a hb, h.2.1] using h.1

private theorem meet_pair {l r : Finset V} {f : Formula V l} {g : Formula V r}
    {a b : V} (hd : Disjoint l r) (h : (Formula.meet f g hd).eval {a, b} = true) :
    (f.eval {a} = true ∧ g.eval {b} = true) ∨
    (g.eval {a} = true ∧ f.eval {b} = true) := by
  obtain ⟨hf, hg⟩ : f.eval {a, b} = true ∧ g.eval {a, b} = true := by
    simpa only [Formula.eval, Bool.and_eq_true] using h
  have absent {t : Finset V} (v : Formula V t) (ha : a ∉ t) (ht : v.eval {a, b} = true) :
      v.eval {b} = true := by rwa [Finset.pair_comm, eval_omit v b ha] at ht
  by_cases ha : a ∈ l
  · have gb := absent g (Finset.disjoint_left.mp hd ha) hg
    have hb : b ∉ l := fun hbl => Finset.disjoint_left.mp hd hbl (single_mem gb)
    exact Or.inl ⟨(eval_omit f a hb) ▸ hf, gb⟩
  · have fb := absent f ha hf
    have hb : b ∉ r := Finset.disjoint_left.mp hd (single_mem fb)
    exact Or.inr ⟨(eval_omit g a hb) ▸ hg, fb⟩

private theorem pair_of_singles {l r : Finset V} {f : Formula V l} {g : Formula V r}
    {a b : V} (hd : Disjoint l r) (hfa : f.eval {a} = true) (hgb : g.eval {b} = true) :
    (Formula.meet f g hd).eval {a, b} = true := by
  have hb : b ∉ l := fun hbl => Finset.disjoint_left.mp hd hbl (single_mem hgb)
  have ha : a ∉ r := Finset.disjoint_left.mp hd (single_mem hfa)
  have gpair : g.eval {a, b} = true := by rw [Finset.pair_comm, eval_omit g b ha]; exact hgb
  simp only [Formula.eval, Bool.and_eq_true]
  exact ⟨(eval_omit f a hb).trans hfa, gpair⟩

private theorem join_pair {l r : Finset V} {f : Formula V l} {g : Formula V r}
    {a b : V} {hd : Disjoint l r} (h : MinimalPair (Formula.join f g hd) a b) :
    MinimalPair f a b ∨ MinimalPair g a b := by
  rcases h with ⟨hab, ha, hb⟩
  simp only [Formula.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hab ha hb
  exact hab.elim (fun hf => Or.inl ⟨hf, ha.1, hb.1⟩) (fun hg => Or.inr ⟨hg, ha.2, hb.2⟩)

/-- Three two-element minimal satisfying inputs along a path force the fourth
corner. In particular a one-hot communication table with these three corners,
a missing fourth corner, and rejected singleton inputs has no read-once
monotone formula. -/
private theorem minimalPair_fourthCorner {s : Finset V} (f : Formula V s) {a b c d : V}
    (ab : MinimalPair f a b) (cb : MinimalPair f c b) (cd : MinimalPair f c d) :
    MinimalPair f a d := by
  refine ⟨?_, ab.2.1, cd.2.2⟩
  induction f with
  | var v =>
    simp [MinimalPair, Formula.eval] at ab
    tauto
  | meet left right hd ihl ihr =>
    have exclusive {x : V} (hl : left.eval {x} = true) (hr : right.eval {x} = true) : False :=
      Finset.disjoint_left.mp hd (single_mem hl) (single_mem hr)
    have reverse {x y : V} (hr : right.eval {x} = true) (hl : left.eval {y} = true) :
        (Formula.meet left right hd).eval {x, y} = true := by
      rw [Finset.pair_comm]
      exact pair_of_singles hd hl hr
    rcases meet_pair hd ab.1 with ⟨la, rb⟩ | ⟨ra, lb⟩ <;>
      rcases meet_pair hd cb.1 with ⟨lc, rb'⟩ | ⟨rc, lb'⟩ <;>
      rcases meet_pair hd cd.1 with ⟨lc', rd⟩ | ⟨rc', ld⟩
    all_goals first | exact pair_of_singles hd la rd | exact reverse ra ld |
      exact (exclusive lb' rb).elim | exact (exclusive lb rb').elim |
      exact (exclusive lc rc').elim | exact (exclusive lc' rc).elim
  | join left right hd ihl ihr =>
    have clash {x : V} (leftMem : x ∈ _) (rightMem : x ∈ _) : False :=
      Finset.disjoint_left.mp hd leftMem rightMem
    have x := join_pair ab
    have y := join_pair cb
    have z := join_pair cd
    rcases x with A | A <;> rcases y with B | B <;> rcases z with C | C
    all_goals first
      | exact (by simpa only [Formula.eval, Bool.or_eq_true] using
          (Or.inl (ihl A B C) : left.eval {a,d} = true ∨ right.eval {a,d} = true))
      | exact (by simpa only [Formula.eval, Bool.or_eq_true] using
          (Or.inr (ihr A B C) : left.eval {a,d} = true ∨ right.eval {a,d} = true))
      | exact (clash (pair_mem A).2 (pair_mem B).2).elim
      | exact (clash (pair_mem B).2 (pair_mem A).2).elim
      | exact (clash (pair_mem B).1 (pair_mem C).1).elim
      | exact (clash (pair_mem C).1 (pair_mem B).1).elim


private theorem eval_mono {s x y : Finset V} (f : Formula V s) (h : x ⊆ y)
    (hx : f.eval x = true) : f.eval y = true := by
  induction f with
  | var v => simpa [Formula.eval] using h (by simpa [Formula.eval] using hx : v ∈ x)
  | meet left right hd ihl ihr =>
    simp only [Formula.eval, Bool.and_eq_true] at hx ⊢
    exact ⟨ihl hx.1, ihr hx.2⟩
  | join left right hd ihl ihr =>
    simp only [Formula.eval, Bool.or_eq_true] at hx ⊢
    exact hx.imp ihl ihr

/-- A three-one submatrix with a missing fourth corner excludes a read-once
monotone formula when the row and the column opposite that corner each contain
a zero. All six assumptions refer only to promised row-column inputs. -/
theorem oneHot_missingCorner {X Y : Type*} (table : X → Y → Bool)
    (row : X → V) (col : Y → V) {r u : X} {c v : Y}
    (rc : table r c = true) (uc : table u c = true) (uv : table u v = true)
    (rv : table r v = false) (rowZero : ∃ j, table u j = false)
    (colZero : ∃ i, table i c = false) :
    ¬ ∃ (s : Finset V) (f : Formula V s), ∀ i j, f.eval {row i, col j} = table i j := by
  rintro ⟨s, f, represents⟩
  have zeros {i j} (hz : table i j = false) :
      f.eval {row i} = false ∧ f.eval {col j} = false := by
    have neg := (represents i j).trans hz
    have reject {x : V} (hx : x ∈ ({row i, col j} : Finset V)) : f.eval {x} = false := by
      cases eq : f.eval {x} with
      | false => rfl
      | true =>
        have accepted := eval_mono f (Finset.singleton_subset_iff.mpr hx) eq
        simp [neg] at accepted
    exact ⟨reject (by simp), reject (by simp)⟩
  obtain ⟨j, hj⟩ := rowZero
  obtain ⟨i, hi⟩ := colZero
  have corner := zeros rv
  have rzero := (zeros hj).1
  have czero := (zeros hi).2
  have first : MinimalPair f (row r) (col c) := ⟨(represents _ _).trans rc, corner.1, czero⟩
  have second : MinimalPair f (row u) (col c) := ⟨(represents _ _).trans uc, rzero, czero⟩
  have third : MinimalPair f (row u) (col v) := ⟨(represents _ _).trans uv, rzero, corner.2⟩
  have answer := (minimalPair_fourthCorner f first second third).1
  rw [represents, rv] at answer
  contradiction

end PEqualNP.ReadOncePairs
