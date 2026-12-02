import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Diagonal restrictions of Boolean communication matrices

A shared label with `q` possible values has the identity matrix as its two-party tensor.
Restricting a table to a copy of this matrix gives a certificate over every field. For
two Euclidean sites, the paper assigns this diagonal the distance between the sites
times the base-two logarithm of `q`. The distance-weighted log-rank inequality below
records the resulting two-site estimate.
[Euclidean prices, Theorem 1.1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2) · [Spectral prices and shared labels, §§2.1–2.2](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=7)

For a network cut, supply its factorization through the boundary alphabet as
`factors`. For a Boolean rectangle cover, supply an exact union of rectangles as
`cover`. The rectangles may overlap. The example uses zero-based row and column
indices from P vs NP desk unit `L-meta-124683`.
-/

namespace PEqualNP.DiagonalRestriction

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

/-- A factorization through a finite boundary alphabet needs at least as many
states as the diagonal has labels. -/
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

namespace Table1567445865

def table (x y : Fin 6) : Bool := (1567445865 : ℕ).testBit (6 * x.val + y.val)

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

end Table1567445865

/-- The incidence table for independent copies accepts when every coordinate accepts. -/
def tensorPowerTable {α β : Type*} (A : α → β → Bool) (t : ℕ)
    (x : Fin t → α) (y : Fin t → β) : Bool :=
  decide (∀ s, A (x s) (y s) = true)

/-- Tensoring a diagonal witness for each copy gives one witness with a tuple of labels. -/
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

namespace Table1567445865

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

end Table1567445865

/-- A rectangle containing two marked cells must contain both crossed cells. -/
theorem foolingSet_cover_lower_bound {ι α β : Type*} [Fintype ι] {k : ℕ}
    (A : α → β → Bool) (row : ι → α) (col : ι → β)
    (marked : ∀ i, A (row i) (col i) = true)
    (separate : ∀ i j, A (row i) (col j) = true → A (row j) (col i) = true → i = j)
    (left : Fin k → Set α) (right : Fin k → Set β)
    (cover : ∀ x y, A x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) : Fintype.card ι ≤ k := by
  classical
  have coversMarked (i : ι) := (cover (row i) (col i)).mp (marked i)
  choose rect member using coversMarked
  have injective : Function.Injective rect := by
    intro i j eq
    apply separate i j
    · apply (cover _ _).mpr
      exact ⟨rect i, (member i).1, by rw [eq]; exact (member j).2⟩
    · apply (cover _ _).mpr
      exact ⟨rect j, (member j).1, by rw [← eq]; exact (member i).2⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective rect injective

theorem tensorPower_foolingSet_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (marked : ∀ i, A (row i) (col i) = true)
    (separate : ∀ i j, A (row i) (col j) = true → A (row j) (col i) = true → i = j)
    (t : ℕ) (left : Fin k → Set (Fin t → α)) (right : Fin k → Set (Fin t → β))
    (cover : ∀ x y, tensorPowerTable A t x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    q ^ t ≤ k := by
  let rows (i : Fin t → Fin q) (s : Fin t) := row (i s)
  let cols (i : Fin t → Fin q) (s : Fin t) := col (i s)
  have hit (i : Fin t → Fin q) : tensorPowerTable A t (rows i) (cols i) = true := by
    apply decide_eq_true
    exact fun s => marked (i s)
  have crossed (i j : Fin t → Fin q) (hij : tensorPowerTable A t (rows i) (cols j) = true)
      (hji : tensorPowerTable A t (rows j) (cols i) = true) : i = j := by
    change decide (∀ s, A (row (i s)) (col (j s)) = true) = true at hij
    change decide (∀ s, A (row (j s)) (col (i s)) = true) = true at hji
    funext s
    exact separate (i s) (j s) (of_decide_eq_true hij s) (of_decide_eq_true hji s)
  simpa using foolingSet_cover_lower_bound (tensorPowerTable A t) rows cols hit crossed left right cover

/-- The two endpoints may each mark a bit, provided they do not both mark it. -/
def disjointBit (x y : Fin 2) : Bool := decide (x = 0 ∨ y = 0)

/-- Covering exactly the disjoint pairs of binary strings of length n requires and permits 2^n rectangles. -/
theorem disjointness_rectangle_cover_number (n : ℕ) :
    (∃ left right : Fin (2 ^ n) → Set (Fin n → Fin 2),
      ∀ x y, tensorPowerTable disjointBit n x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) ∧
    (∀ (k : ℕ) (left right : Fin k → Set (Fin n → Fin 2)),
      (∀ x y, tensorPowerTable disjointBit n x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) →
      2 ^ n ≤ k) := by
  classical
  constructor
  · let labels : (Fin n → Fin 2) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun i => {labels.symm i}, fun i => {y | tensorPowerTable disjointBit n (labels.symm i) y = true}, ?_⟩
    intro x y
    constructor
    · intro h
      refine ⟨labels x, ?_, ?_⟩
      · simp
      · simpa using h
    · rintro ⟨i, hx, hy⟩
      have eq : x = labels.symm i := hx
      change tensorPowerTable disjointBit n (labels.symm i) y = true at hy
      rw [eq]
      exact hy
  · intro k left right cover
    let rows : Fin 2 → Fin 2 := id
    let cols : Fin 2 → Fin 2 := ![1, 0]
    have marked : ∀ i, disjointBit (rows i) (cols i) = true := by decide +kernel
    have separate : ∀ i j, disjointBit (rows i) (cols j) = true →
        disjointBit (rows j) (cols i) = true → i = j := by decide +kernel
    exact tensorPower_foolingSet_cover_lower_bound disjointBit rows cols marked separate n left right cover

/-- Take the product of one covering rectangle per coordinate. Overlaps are allowed. -/
theorem tensorPower_cover_upper {α β : Type*} {k : ℕ} (A : α → β → Bool)
    (left : Fin k → Set α) (right : Fin k → Set β)
    (cover : ∀ x y, A x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) (t : ℕ) :
    ∃ (rectLeft : Fin (k ^ t) → Set (Fin t → α)) (rectRight : Fin (k ^ t) → Set (Fin t → β)),
      ∀ x y, tensorPowerTable A t x y = true ↔ ∃ i, x ∈ rectLeft i ∧ y ∈ rectRight i := by
  classical
  let labels : (Fin t → Fin k) ≃ Fin (k ^ t) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => {x | ∀ s, x s ∈ left (labels.symm i s)},
    fun i => {y | ∀ s, y s ∈ right (labels.symm i s)}, ?_⟩
  intro x y
  change decide (∀ s, A (x s) (y s) = true) = true ↔
    ∃ i, (∀ s, x s ∈ left (labels.symm i s)) ∧ (∀ s, y s ∈ right (labels.symm i s))
  rw [decide_eq_true_eq]
  constructor
  · intro h
    choose label hx hy using fun s => (cover (x s) (y s)).mp (h s)
    exact ⟨labels label, by simpa using hx, by simpa using hy⟩
  · rintro ⟨i, hx, hy⟩ s
    exact (cover _ _).mpr ⟨_, hx s, hy s⟩

/-- A right inverse for the incidence matrix tensors to a right inverse for any number
of independent copies. The rank of each power is its full dimension. -/
theorem tensorPower_rank_of_rightInverse (K : Type*) [Field K] {α : Type*} [Fintype α]
    [DecidableEq α] (A : α → α → Bool) (inverse : Matrix α α K)
    (cancels : incidenceMatrix K A * inverse = 1) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable A t)).rank = (Fintype.card α) ^ t := by
  classical
  let M := incidenceMatrix K (tensorPowerTable A t)
  let N : Matrix (Fin t → α) (Fin t → α) K := fun x y => ∏ s, inverse (x s) (y s)
  have entry (x y : Fin t → α) : M x y = ∏ s, incidenceMatrix K A (x s) (y s) := by
    simp [M, incidenceMatrix, tensorPowerTable, Fintype.prod_boole]
  have concat : M * N = 1 := by
    ext x y
    change (∑ z, M x z * ∏ s, inverse (z s) (y s)) = _
    simp_rw [entry, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (s : Fin t) (j : α) => incidenceMatrix K A (x s) j * inverse j (y s))]
    have base (s : Fin t) :
        (∑ j, incidenceMatrix K A (x s) j * inverse j (y s)) = if x s = y s then 1 else 0 := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun cancels (x s)) (y s)
    simp only [base, Fintype.prod_boole, Matrix.one_apply, funext_iff]
    split_ifs <;> rfl
  change M.rank = _
  apply Nat.le_antisymm
  · simpa using Matrix.rank_le_card_width M
  · have lower := Matrix.rank_mul_le_left M N
    simpa [concat] using lower

namespace Table1567445865

private def markedRow : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
private def markedCol : Fin 5 → Fin 6 := ![3, 2, 4, 1, 0]
private def leftMask : Fin 5 → ℕ := ![1, 8, 18, 20, 63]
private def rightMask : Fin 5 → ℕ := ![41, 27, 13, 21, 1]

/-- Five rectangles cover the table, and five pairwise conflicting cells prove optimality.
Both certificates tensor, so the overlapping rectangle-cover number is exactly `5 ^ t`. -/
theorem tensorPower_rectangle_cover_number (t : ℕ) :
    (∃ left right : Fin (5 ^ t) → Set (Fin t → Fin 6),
      ∀ x y, tensorPowerTable table t x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) ∧
    (∀ (k : ℕ) (left right : Fin k → Set (Fin t → Fin 6)),
      (∀ x y, tensorPowerTable table t x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) →
      5 ^ t ≤ k) := by
  constructor
  · apply tensorPower_cover_upper table (fun i => {x : Fin 6 | (leftMask i).testBit x.val = true})
      (fun i => {y : Fin 6 | (rightMask i).testBit y.val = true})
    decide +kernel
  · intro k left right cover
    apply tensorPower_foolingSet_cover_lower_bound table markedRow markedCol _ _ t left right cover
    all_goals decide +kernel

private def inverseEntry : Fin 6 → Fin 6 → ℤ := ![
  ![0, 0, 0, 0, 0, 1], ![0, 1, 1, 1, -2, -1], ![0, 1, 1, 0, -1, -1],
  ![0, 0, -1, 0, 1, 0], ![0, -1, 0, 0, 1, 0], ![1, 0, 1, 0, -1, -1]]

/-- The integer incidence matrix has an integer right inverse, so it keeps full rank
over every field, including fields of positive characteristic, for all powers. -/
theorem tensorPower_rank (K : Type*) [Field K] (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable table t)).rank = 6 ^ t := by
  have certificate : ∀ i j : Fin 6,
      (∑ k, (if table i k then (1 : ℤ) else 0) * inverseEntry k j) =
        if i = j then 1 else 0 := by decide +kernel
  let inverse : Matrix (Fin 6) (Fin 6) K := fun i j => (inverseEntry i j : K)
  have cancels : incidenceMatrix K table * inverse = 1 := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) (certificate i j)
    change (∑ k, (if table i k then (1 : K) else 0) * (inverseEntry k j : K)) = if i = j then 1 else 0
    simpa [ite_mul] using h
  simpa using tensorPower_rank_of_rightInverse K table inverse cancels t

/-- The exact flattening rank bounds the number of states on any linear cut. -/
theorem tensorPower_cut_capacity (K : Type*) [Field K] (t h : ℕ)
    (L : Matrix (Fin t → Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin t → Fin 6) K)
    (factors : incidenceMatrix K (tensorPowerTable table t) = L * R) : 6 ^ t ≤ 2 ^ h := by
  calc
    6 ^ t = (incidenceMatrix K (tensorPowerTable table t)).rank := (tensorPower_rank K t).symm
    _ = (L * R).rank := congrArg Matrix.rank factors
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ 2 ^ h := by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width L

theorem twoCopy_cut_needs_six_bits (K : Type*) [Field K] {h : ℕ}
    (L : Matrix (Fin 2 → Fin 6) (Fin (2 ^ h)) K) (R : Matrix (Fin (2 ^ h)) (Fin 2 → Fin 6) K)
    (factors : incidenceMatrix K (tensorPowerTable table 2) = L * R) : 6 ≤ h := by
  have capacity := tensorPower_cut_capacity K 2 h L R factors
  by_contra small
  have atMost : h ≤ 5 := by omega
  have bits : (2 : ℕ) ^ h ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) atMost
  norm_num at capacity bits
  omega

end Table1567445865

end PEqualNP.DiagonalRestriction

/-!
## Flattening rank for an arbitrary finite table

The following results compute how the two-site flattening rank changes under
independent copies. They also give the smallest alphabet of a linear cut. The
second six-by-six table comes from desk unit `L-meta-125265`.
-/

namespace PEqualNP.DiagonalRestriction

/-- The entry for independent copies is the product of the corresponding entries. -/
def matrixTensorPower {K α β : Type*} [CommMonoid K] (A : Matrix α β K) (t : ℕ) :
    Matrix (Fin t → α) (Fin t → β) K := fun x y => ∏ s, A (x s) (y s)

theorem matrixTensorPower_mul {K α β γ : Type*} [CommSemiring K] [Fintype β]
    (A : Matrix α β K) (B : Matrix β γ K) (t : ℕ) :
    matrixTensorPower (A * B) t = matrixTensorPower A t * matrixTensorPower B t := by
  classical
  ext x y
  change (∏ s, ∑ j, A (x s) j * B j (y s)) =
    ∑ z : Fin t → β, (∏ s, A (x s) (z s)) * (∏ s, B (z s) (y s))
  simp_rw [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun s j => A (x s) j * B j (y s))

theorem matrixTensorPower_one {K α : Type*} [CommSemiring K] [DecidableEq α] (t : ℕ) :
    matrixTensorPower (1 : Matrix α α K) t = 1 := by
  ext x y
  simp only [matrixTensorPower, Matrix.one_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem split_rank_factorization {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (A : Matrix α β K) :
    ∃ (L : Matrix α (Fin A.rank) K) (R : Matrix (Fin A.rank) β K)
      (leftInv : Matrix (Fin A.rank) α K) (rightInv : Matrix β (Fin A.rank) K),
      A = L * R ∧ leftInv * L = 1 ∧ R * rightInv = 1 := by
  classical
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) := (Module.finBasis K (LinearMap.range f)).equivFun
  let l : (Fin A.rank → K) →ₗ[K] (α → K) := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let r : (β → K) →ₗ[K] (Fin A.rank → K) := e.toLinearMap.comp f.rangeRestrict
  have hl : Function.Injective l := Subtype.val_injective.comp e.symm.injective
  have hr : Function.Surjective r := e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨li, hli⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  obtain ⟨ri, hri⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  have hcomp : l.comp r = f := by
    apply LinearMap.ext
    intro x
    change (↑(e.symm (e (f.rangeRestrict x))) : α → K) = f x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, LinearMap.toMatrix' li,
    LinearMap.toMatrix' ri, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hcomp]
    change A = LinearMap.toMatrix' (Matrix.toLin' A)
    simp
  · rw [← LinearMap.toMatrix'_comp, hli, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hri, LinearMap.toMatrix'_id]

/-- Flattening rank is multiplicative under independent copies, for every finite
rectangular matrix over any field. The empty power has rank one. -/
theorem matrixTensorPower_rank {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (A : Matrix α β K) (t : ℕ) : (matrixTensorPower A t).rank = A.rank ^ t := by
  classical
  obtain ⟨L, R, Li, Ri, factors, linv, rinv⟩ := split_rank_factorization A
  have ht : matrixTensorPower A t = matrixTensorPower L t * matrixTensorPower R t :=
    (congrArg (fun B => matrixTensorPower B t) factors).trans (matrixTensorPower_mul L R t)
  have hi : matrixTensorPower Li t * matrixTensorPower A t * matrixTensorPower Ri t = 1 := by
    rw [ht, ← Matrix.mul_assoc, ← matrixTensorPower_mul, linv, matrixTensorPower_one,
      Matrix.one_mul, ← matrixTensorPower_mul, rinv, matrixTensorPower_one]
  apply Nat.le_antisymm
  · calc
      (matrixTensorPower A t).rank = _ := congrArg Matrix.rank ht
      _ ≤ (matrixTensorPower L t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ A.rank ^ t := by simpa using Matrix.rank_le_card_width (matrixTensorPower L t)
  · calc
      A.rank ^ t = (1 : Matrix (Fin t → Fin A.rank) (Fin t → Fin A.rank) K).rank := by simp
      _ = _ := congrArg Matrix.rank hi.symm
      _ ≤ (matrixTensorPower Li t * matrixTensorPower A t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (matrixTensorPower A t).rank := Matrix.rank_mul_le_right _ _

/-- The matrix of independent Boolean copies is the coefficientwise tensor power
of the original incidence matrix. -/
theorem tensorPowerTable_rank (K : Type*) [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (A : α → β → Bool) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable A t)).rank = (incidenceMatrix K A).rank ^ t := by
  classical
  have entry : incidenceMatrix K (tensorPowerTable A t) = matrixTensorPower (incidenceMatrix K A) t := by
    ext x y
    simp [incidenceMatrix, matrixTensorPower, tensorPowerTable, Fintype.prod_boole]
  rw [entry, matrixTensorPower_rank]

/-- A finite matrix factors through an alphabet of size s if its two linear factors
have s internal coordinates. -/
def HasLinearFactorization {K α β : Type*} [Semiring K] (A : Matrix α β K) (s : ℕ) : Prop :=
  ∃ (L : Matrix α (Fin s) K) (R : Matrix (Fin s) β K), A = L * R

theorem hasLinearFactorization_iff {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    (A : Matrix α β K) (s : ℕ) : HasLinearFactorization A s ↔ A.rank ≤ s := by
  classical
  constructor
  · rintro ⟨L, R, rfl⟩
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)
  · intro h
    obtain ⟨L, R, _, _, factors, _, _⟩ := split_rank_factorization A
    let grow : Fin A.rank → Fin s := Fin.castLE h
    let E : Matrix (Fin A.rank) (Fin s) K := fun i j => if grow i = j then 1 else 0
    have cancel : E * E.transpose = 1 := by
      ext i j
      change (∑ k : Fin s, (if grow i = k then (1 : K) else 0) * (if grow j = k then 1 else 0)) =
        if i = j then 1 else 0
      simp [grow, eq_comm]
    refine ⟨L * E, E.transpose * R, ?_⟩
    calc
      A = L * R := factors
      _ = (L * E) * (E.transpose * R) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, cancel, Matrix.one_mul]

/-- For an arbitrary finite table, an h-bit linear cut can implement t independent
copies exactly when its alphabet contains at least rank(A)^t states. -/
theorem tensorPowerTable_linearCut_iff (K : Type*) [Field K] {α β : Type*}
    [Fintype α] [Fintype β] (A : α → β → Bool) (t h : ℕ) :
    HasLinearFactorization (incidenceMatrix K (tensorPowerTable A t)) (2 ^ h) ↔
      (incidenceMatrix K A).rank ^ t ≤ 2 ^ h := by
  rw [hasLinearFactorization_iff, tensorPowerTable_rank]


end PEqualNP.DiagonalRestriction


namespace PEqualNP.DiagonalRestriction

/-- The two-site distance-weighted log rank scales linearly with the number of copies. -/
theorem tensorPowerTable_distance_log_rank (K X : Type*) [Field K] [PseudoMetricSpace X]
    {α β : Type*} [Fintype α] [Fintype β] (A : α → β → Bool) (t : ℕ) (x y : X) :
    dist x y * Real.logb 2 ((incidenceMatrix K (tensorPowerTable A t)).rank : ℝ) =
      (t : ℝ) * (dist x y * Real.logb 2 ((incidenceMatrix K A).rank : ℝ)) := by
  rw [tensorPowerTable_rank, Nat.cast_pow, Real.logb_pow]
  ring

/-- An exact rectangle-cover number permits overlaps between the rectangles. -/
def HasRectangleCoverNumber {α β : Type*} (A : α → β → Bool) (q : ℕ) : Prop :=
  (∃ (left : Fin q → Set α) (right : Fin q → Set β),
    ∀ x y, A x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) ∧
  (∀ (k : ℕ) (left : Fin k → Set α) (right : Fin k → Set β),
    (∀ x y, A x y = true ↔ ∃ i, x ∈ left i ∧ y ∈ right i) → q ≤ k)

namespace Table1955048825

def table (x y : Fin 6) : Bool := (1955048825 : ℕ).testBit (6 * x.val + y.val)

private def markedRow : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
private def markedCol : Fin 5 → Fin 6 := ![3, 2, 1, 5, 0]
private def leftMask : Fin 5 → ℕ := ![4, 18, 43, 1, 8]
private def rightMask : Fin 5 → ℕ := ![58, 52, 1, 56, 32]

theorem tensorPower_rectangle_cover_number (t : ℕ) :
    HasRectangleCoverNumber (tensorPowerTable table t) (5 ^ t) := by
  constructor
  · apply tensorPower_cover_upper table (fun i => {x : Fin 6 | (leftMask i).testBit x.val = true})
      (fun i => {y : Fin 6 | (rightMask i).testBit y.val = true})
    decide +kernel
  · intro k left right cover
    apply tensorPower_foolingSet_cover_lower_bound table markedRow markedCol _ _ t left right cover
    all_goals decide +kernel

private def minorRow : Fin 5 → Fin 6 := ![0, 2, 3, 4, 5]
private def minorCol : Fin 5 → Fin 6 := ![0, 1, 2, 3, 5]
private def inverseEntry : Fin 5 → Fin 5 → ℤ := ![
  ![0, 0, 0, 0, 1], ![-1, 1, 0, 0, 1], ![0, 0, -1, 1, 1],
  ![1, 0, -1, 0, 0], ![0, 0, 1, 0, -1]]

private def reconstruction (i : Fin 5) (j : Fin 6) : Bool :=
  if j = 4 then decide (i = 2 ∨ i = 3) else decide (minorCol i = j)

/-- Five columns generate the whole table. A unimodular minor certifies their
linear independence over every field. -/
theorem rank_five (K : Type*) [Field K] : (incidenceMatrix K table).rank = 5 := by
  classical
  let M := incidenceMatrix K table
  let L : Matrix (Fin 6) (Fin 5) K := fun i j => M i (minorCol j)
  let R := incidenceMatrix K reconstruction
  have entries : ∀ i j : Fin 6, (if table i j then (1 : ℤ) else 0) =
      ∑ k : Fin 5, (if table i (minorCol k) then (1 : ℤ) else 0) *
        (if reconstruction k j then (1 : ℤ) else 0) := by decide +kernel
  have generates : M = L * R := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) (entries i j)
    change (if table i j then (1 : K) else 0) =
      ∑ k : Fin 5, (if table i (minorCol k) then (1 : K) else 0) *
        (if reconstruction k j then (1 : K) else 0)
    simpa [ite_mul] using h
  let S := M.submatrix minorRow minorCol
  let inv : Matrix (Fin 5) (Fin 5) K := fun i j => (inverseEntry i j : K)
  have entries' : ∀ i j : Fin 5,
      (∑ k : Fin 5, (if table (minorRow i) (minorCol k) then (1 : ℤ) else 0) * inverseEntry k j) =
        if i = j then 1 else 0 := by decide +kernel
  have cancels : S * inv = 1 := by
    ext i j
    have h := congrArg (fun z : ℤ => (z : K)) (entries' i j)
    change (∑ k : Fin 5, (if table (minorRow i) (minorCol k) then (1 : K) else 0) *
      (inverseEntry k j : K)) = if i = j then 1 else 0
    simpa [ite_mul] using h
  change M.rank = 5
  apply Nat.le_antisymm
  · calc
      M.rank = (L * R).rank := congrArg Matrix.rank generates
      _ ≤ L.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 5 := by simpa using Matrix.rank_le_card_width L
  · calc
      5 = (1 : Matrix (Fin 5) (Fin 5) K).rank := by simp
      _ = (S * inv).rank := congrArg Matrix.rank cancels.symm
      _ ≤ S.rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := Matrix.rank_submatrix_le M minorRow minorCol

theorem tensorPower_rank (K : Type*) [Field K] (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable table t)).rank = 5 ^ t := by
  rw [tensorPowerTable_rank, rank_five]

end Table1955048825

/-- The two six-by-six desk tables have the same exact rectangle-cover number
in every independent power and different ranks in every positive power. -/
theorem deskTables_cover_and_rank (K : Type*) [Field K] (t : ℕ) :
    HasRectangleCoverNumber (tensorPowerTable Table1567445865.table t) (5 ^ t) ∧
    HasRectangleCoverNumber (tensorPowerTable Table1955048825.table t) (5 ^ t) ∧
    (incidenceMatrix K (tensorPowerTable Table1567445865.table t)).rank = 6 ^ t ∧
    (incidenceMatrix K (tensorPowerTable Table1955048825.table t)).rank = 5 ^ t :=
  ⟨Table1567445865.tensorPower_rectangle_cover_number t, Table1955048825.tensorPower_rectangle_cover_number t,
   Table1567445865.tensorPower_rank K t, Table1955048825.tensorPower_rank K t⟩

/-- Two copies of the first table need exactly six binary cut bits. Two copies of
the second need exactly five. Both cuts are arbitrary linear factorizations over K. -/
theorem deskTables_twoCopy_linearCuts (K : Type*) [Field K] (h : ℕ) :
    (HasLinearFactorization (incidenceMatrix K (tensorPowerTable Table1567445865.table 2)) (2 ^ h) ↔ 6 ≤ h) ∧
    (HasLinearFactorization (incidenceMatrix K (tensorPowerTable Table1955048825.table 2)) (2 ^ h) ↔ 5 ≤ h) := by
  rw [hasLinearFactorization_iff, hasLinearFactorization_iff,
    Table1567445865.tensorPower_rank, Table1955048825.tensorPower_rank]
  constructor
  · constructor
    · intro cap
      by_contra small
      have ub : (2 : ℕ) ^ h ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at cap ub
      omega
    · intro enough
      exact (show (6 : ℕ) ^ 2 ≤ 2 ^ 6 by decide).trans (Nat.pow_le_pow_right (by decide) enough)
  · constructor
    · intro cap
      by_contra small
      have ub : (2 : ℕ) ^ h ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at cap ub
      omega
    · intro enough
      exact (show (5 : ℕ) ^ 2 ≤ 2 ^ 5 by decide).trans (Nat.pow_le_pow_right (by decide) enough)


end PEqualNP.DiagonalRestriction

namespace PEqualNP.DiagonalRestriction

/-- A unit upper triangular submatrix certifies its width as a rank lower bound in every characteristic. -/
theorem triangular_rank_lower_bound (K : Type*) [Field K] {α β : Type*} [Fintype β] {q : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (marked : ∀ i, A (row i) (col i) = true)
    (below : ∀ i j, j < i → A (row i) (col j) = false) :
    q ≤ (incidenceMatrix K A).rank := by
  classical
  let B := (incidenceMatrix K A).submatrix row col
  have upper : B.IsUpperTriangular := by
    intro i j h
    change (if A (row i) (col j) then (1 : K) else 0) = 0
    simp [below i j h]
  have determinant : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular upper]
    simp [B, Matrix.submatrix, incidenceMatrix, marked]
  have rank := Matrix.rank_of_det_ne_zero (show B.det ≠ 0 by rw [determinant]; exact one_ne_zero)
  have bound := (incidenceMatrix K A).rank_submatrix_le row col
  change B.rank ≤ _ at bound
  simpa only [rank, Fintype.card_fin] using bound

/-- The marked diagonal of an upper triangular submatrix gives a fooling set in every tensor power. -/
theorem triangular_tensorPower_cover_lower_bound {α β : Type*} {q k : ℕ}
    (A : α → β → Bool) (row : Fin q → α) (col : Fin q → β)
    (marked : ∀ i, A (row i) (col i) = true)
    (below : ∀ i j, j < i → A (row i) (col j) = false)
    (t : ℕ) (left : Fin k → Set (Fin t → α)) (right : Fin k → Set (Fin t → β))
    (cover : ∀ x y, tensorPowerTable A t x y = true ↔ ∃ a, x ∈ left a ∧ y ∈ right a) :
    q ^ t ≤ k := by
  apply tensorPower_foolingSet_cover_lower_bound A row col marked _ t left right cover
  intro i j hij hji
  by_contra h
  rcases lt_or_gt_of_ne h with ij | ji
  · simp [below j i ij] at hji
  · simp [below i j ji] at hij

/-- A full triangular restriction makes both the tensor-power rank and the rectangle-cover number exact. -/
theorem triangular_tensorPower_exact (K : Type*) [Field K] {n : ℕ} (A : Fin n → Fin n → Bool)
    (row col : Fin n → Fin n) (marked : ∀ i, A (row i) (col i) = true)
    (below : ∀ i j, j < i → A (row i) (col j) = false) (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable A t)).rank = n ^ t ∧
      HasRectangleCoverNumber (tensorPowerTable A t) (n ^ t) := by
  have rank : (incidenceMatrix K A).rank = n := le_antisymm
    (by simpa using Matrix.rank_le_card_width (incidenceMatrix K A))
    (triangular_rank_lower_bound K A row col marked below)
  constructor
  · rw [tensorPowerTable_rank, rank]
  · constructor
    · apply tensorPower_cover_upper A (fun i : Fin n => {i}) (fun i => {j | A i j = true})
      intro x y
      simp
    · intro k left right cover
      exact triangular_tensorPower_cover_lower_bound A row col marked below t left right cover

namespace Table6661853679

def table (x y : Fin 6) : Bool := (6661853679 : ℕ).testBit (6 * x.val + y.val)
def row : Fin 6 → Fin 6 := ![2, 0, 4, 1, 5, 3]
def col : Fin 6 → Fin 6 := ![4, 5, 3, 0, 1, 2]

theorem triangular : (∀ i, table (row i) (col i) = true) ∧
    (∀ i j, j < i → table (row i) (col j) = false) := by decide +kernel

theorem tensorPower_rank_and_cover (K : Type*) [Field K] (t : ℕ) :
    (incidenceMatrix K (tensorPowerTable table t)).rank = 6 ^ t ∧
      HasRectangleCoverNumber (tensorPowerTable table t) (6 ^ t) :=
  triangular_tensorPower_exact K table row col triangular.1 triangular.2 t

private theorem no_identity_three :
    ¬ ∃ r c : Fin 3 → Fin 6, ∀ i j, table (r i) (c j) = decide (i = j) := by
  have privateColumns : ∀ a b c : Fin 6, ¬ (
      (∃ j, table a j = true ∧ table b j = false ∧ table c j = false) ∧
      (∃ j, table a j = false ∧ table b j = true ∧ table c j = false) ∧
      (∃ j, table a j = false ∧ table b j = false ∧ table c j = true)) := by decide +kernel
  rintro ⟨r, c, diag⟩
  apply privateColumns (r 0) (r 1) (r 2)
  refine ⟨⟨c 0, ?_, ?_, ?_⟩, ⟨c 1, ?_, ?_, ?_⟩, ⟨c 2, ?_, ?_, ?_⟩⟩ <;> simp [diag]

/-- The largest identity restriction has width two on this table. -/
theorem maximum_identity_restriction :
    (∃ r c : Fin 2 → Fin 6, ∀ i j, table (r i) (c j) = decide (i = j)) ∧
    ∀ (q : ℕ) (r c : Fin q → Fin 6), (∀ i j, table (r i) (c j) = decide (i = j)) → q ≤ 2 := by
  constructor
  · exact ⟨![0, 2], ![1, 4], by decide +kernel⟩
  · intro q r c diag
    by_contra tooLarge
    let f : Fin 3 → Fin q := Fin.castLE (by omega)
    apply no_identity_three
    refine ⟨r ∘ f, c ∘ f, ?_⟩
    intro i j
    simpa [Function.comp_def, f, Fin.ext_iff] using diag (f i) (f j)

end Table6661853679
end PEqualNP.DiagonalRestriction
