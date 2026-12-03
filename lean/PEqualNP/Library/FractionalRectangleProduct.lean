import PEqualNP.Library.TensorRectangleCertificate
import Mathlib.Combinatorics.Pigeonhole

/-!
# Fractional rectangle-cover certificates

Repeated rectangles represent a rational cover after clearing denominators.
Repeated accepted cells represent the corresponding dual weights. Both kinds
of witness can be used on independent tables with different alphabets.

The tensor product is the product of Boolean relations. The multiplicative
strategy comes from §2.1 of *Euclidean geometry in the asymptotic spectrum of
tensors*. Fractional covers in communication complexity were studied by
Karchmer, Kushilevitz and Nisan, [doi:10.1137/S0895480192238482](https://doi.org/10.1137/S0895480192238482).
-/

namespace PEqualNP.TensorRectangleCertificate

open scoped BigOperators

/-- Every listed rectangle is contained in the table. Each accepted cell is
in at least `hits` of the `samples` rectangles, counted with multiplicity. -/
structure MultiCover {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : X → Y → Bool) (samples hits : ℕ) where
  left : Fin samples → Finset X
  right : Fin samples → Finset Y
  inside : ∀ c, ∀ x ∈ left c, ∀ y ∈ right c, A x y = true
  often : ∀ x y, A x y = true →
    hits ≤ (Finset.univ.filter fun c => x ∈ left c ∧ y ∈ right c).card

/-- A multiset of accepted cells. Every rectangle contained in the table
contains at most `capacity` marked cells, counted with multiplicity. -/
structure RectanglePacking {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A : X → Y → Bool) (marks capacity : ℕ) where
  row : Fin marks → X
  col : Fin marks → Y
  accepted : ∀ d, A (row d) (col d) = true
  bounded : ∀ (L : Finset X) (R : Finset Y), (∀ x ∈ L, ∀ y ∈ R, A x y = true) →
    (Finset.univ.filter fun d => row d ∈ L ∧ col d ∈ R).card ≤ capacity

/-- If the number of choices is greater than the sum of the bounds on choices
missing each cell, some choice hits every cell. -/
private lemma round_samples {E C : Type*} [Fintype E] [Fintype C]
    (hit : E → C → Prop) (s k : ℕ) [∀ e, DecidablePred (hit e)]
    (enough : ∀ e, s ≤ (Finset.univ.filter (hit e)).card)
    (small : Fintype.card E * (Fintype.card C - s) ^ k < Fintype.card C ^ k) :
    ∃ f : Fin k → C, ∀ e, ∃ j, hit e (f j) := by
  classical
  by_contra! fail
  choose miss hmiss using fail
  have tooMany : Fintype.card E * (Fintype.card C - s) ^ k < Fintype.card (Fin k → C) := by
    simpa using small
  obtain ⟨e, many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card miss tooMany
  let rejected := Finset.univ.filter fun c => ¬hit e c
  have contained : (Finset.univ.filter (fun f => miss f = e)) ⊆
      Fintype.piFinset (fun _ : Fin k => rejected) := by
    intro f hf
    have eq := (Finset.mem_filter.mp hf).2
    apply Fintype.mem_piFinset.mpr
    intro j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hmiss f j⟩
  have complement := Finset.card_filter_add_card_filter_not (s := Finset.univ) (hit e)
  have misses : rejected.card ≤ Fintype.card C - s := by
    change (Finset.univ.filter fun c => ¬hit e c).card ≤ _
    have bound := enough e
    simp only [Finset.card_univ] at complement
    omega
  have upper := Finset.card_le_card contained
  rw [Fintype.card_piFinset_const] at upper
  exact (not_lt_of_ge (upper.trans (Nat.pow_le_pow_left misses k))) many

private lemma product_packing {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (A : ∀ i, X i → Y i → Bool) (d b : I → ℕ) (pack : ∀ i, RectanglePacking (A i) (d i) (b i))
    {k : ℕ} (left : Fin k → Set (∀ i, X i)) (right : Fin k → Set (∀ i, Y i))
    (cover : Covers (tableProduct A) left right) : (∏ i, d i) ≤ k * ∏ i, b i := by
  classical
  let row (p : ∀ i, Fin (d i)) (i : I) := (pack i).row (p i)
  let col (p : ∀ i, Fin (d i)) (i : I) := (pack i).col (p i)
  have positive (p : ∀ i, Fin (d i)) : tableProduct A (row p) (col p) = true :=
    decide_eq_true (fun i => (pack i).accepted (p i))
  choose box member using fun p => (cover (row p) (col p)).mp (positive p)
  by_contra! tooSmall
  have tooMany : Fintype.card (Fin k) * (∏ i, b i) < Fintype.card (∀ i, Fin (d i)) := by
    simpa using tooSmall
  obtain ⟨c, many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card box tooMany
  let L (i : I) := (left c).toFinset.image (fun x => x i)
  let R (i : I) := (right c).toFinset.image (fun y => y i)
  have valid (i : I) : ∀ x ∈ L i, ∀ y ∈ R i, A i x y = true := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have belongs := (cover u v).mpr ⟨c, Set.mem_toFinset.mp hu, Set.mem_toFinset.mp hv⟩
    exact of_decide_eq_true belongs i
  let piece (i : I) := Finset.univ.filter fun j => (pack i).row j ∈ L i ∧ (pack i).col j ∈ R i
  have bound (i : I) : (piece i).card ≤ b i := (pack i).bounded (L i) (R i) (valid i)
  have sub : (Finset.univ.filter (fun p => box p = c)) ⊆ Fintype.piFinset piece := by
    intro p hp
    have eq := (Finset.mem_filter.mp hp).2
    have mem := member p
    rw [eq] at mem
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨row p, Set.mem_toFinset.mpr mem.1, rfl⟩,
      Finset.mem_image.mpr ⟨col p, Set.mem_toFinset.mpr mem.2, rfl⟩⟩
  have size := Finset.card_le_card sub
  rw [Fintype.card_piFinset] at size
  exact (not_lt_of_ge (size.trans (Finset.prod_le_prod fun i _ => bound i))) many

/-- `acceptedCount` is the size of the support of a single Boolean factor. -/
def acceptedCount {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → Bool) : ℕ :=
  Fintype.card {p : X × Y // A p.1 p.2 = true}

private lemma product_rounding {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (A : ∀ i, X i → Y i → Bool) (m s : I → ℕ) (multi : ∀ i, MultiCover (A i) (m i) (s i))
    (k : ℕ) (budget : (∏ i, acceptedCount (A i)) * ((∏ i, m i) - ∏ i, s i) ^ k < (∏ i, m i) ^ k) :
    ∃ (left : Fin k → Set (∀ i, X i)) (right : Fin k → Set (∀ i, Y i)), Covers (tableProduct A) left right := by
  classical
  let E (i : I) := {p : X i × Y i // A i p.1 p.2 = true}
  let C := ∀ i, Fin (m i)
  let good (e : ∀ i, E i) (i : I) := Finset.univ.filter fun j =>
    (e i).val.1 ∈ (multi i).left j ∧ (e i).val.2 ∈ (multi i).right j
  let hit (e : ∀ i, E i) (c : C) := c ∈ Fintype.piFinset (good e)
  have enough (e : ∀ i, E i) : (∏ i, s i) ≤ (Finset.univ.filter (hit e)).card := by
    have eq : Finset.univ.filter (hit e) = Fintype.piFinset (good e) := by ext c; simp [hit]
    rw [eq, Fintype.card_piFinset]
    exact Finset.prod_le_prod fun i _ => (multi i).often _ _ (e i).property
  have size : Fintype.card (∀ i, E i) * (Fintype.card C - ∏ i, s i)^k < (Fintype.card C)^k := by
    simpa only [C, Fintype.card_pi, Fintype.card_fin, E, acceptedCount] using budget
  obtain ⟨f, all⟩ := round_samples hit (∏ i, s i) k enough size
  refine ⟨fun j => {x | ∀ i, x i ∈ (multi i).left (f j i)},
    fun j => {y | ∀ i, y i ∈ (multi i).right (f j i)}, ?_⟩
  intro x y
  change decide (∀ i, A i (x i) (y i) = true) = true ↔
    ∃ j, (∀ i, x i ∈ (multi i).left (f j i)) ∧ (∀ i, y i ∈ (multi i).right (f j i))
  rw [decide_eq_true_eq]
  constructor
  · intro h
    let e (i : I) : E i := ⟨(x i, y i), h i⟩
    obtain ⟨j,hj⟩ := all e
    have mem := Fintype.mem_piFinset.mp hj
    exact ⟨j, fun i => (Finset.mem_filter.mp (mem i)).2.1, fun i => (Finset.mem_filter.mp (mem i)).2.2⟩
  · rintro ⟨j,hx,hy⟩ i
    exact (multi i).inside _ _ (hx i) _ (hy i)

/-- Dual weights bound every ordinary cover of a product, including rectangles
whose row and column sets couple the coordinates. A product multicover rounds
to an ordinary cover whenever the displayed finite counting inequality holds. -/
theorem fractionalProduct_bounds {I : Type*} [Fintype I] [DecidableEq I] {X Y : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (A : ∀ i, X i → Y i → Bool) (d b m s : I → ℕ)
    (pack : ∀ i, RectanglePacking (A i) (d i) (b i)) (multi : ∀ i, MultiCover (A i) (m i) (s i)) :
    (∀ k (L : Fin k → Set (∀ i, X i)) (R : Fin k → Set (∀ i, Y i)), Covers (tableProduct A) L R →
      (∏ i, d i) ≤ k * ∏ i, b i) ∧
    (∀ k, (∏ i, acceptedCount (A i)) * ((∏ i, m i) - ∏ i, s i)^k < (∏ i, m i)^k →
      ∃ (L : Fin k → Set (∀ i, X i)) (R : Fin k → Set (∀ i, Y i)), Covers (tableProduct A) L R) :=
  ⟨fun _ L R h => product_packing A d b pack L R h, product_rounding A m s multi⟩

end PEqualNP.TensorRectangleCertificate
