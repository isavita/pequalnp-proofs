import PEqualNP.Methods.OneHotCircuitRank
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

/-!
# Circuit lower bounds for separately encoded tensor coordinates

Each copy has its own block of row and column input wires. Restrict all but one
coordinate to an accepting entry of the base table. In each surviving coordinate
the circuit must distinguish enough row and column labels to support the matrix
rank. The blocks are disjoint, so the numbers of observed labels add.
-/

namespace PEqualNP.DiagonalRestriction

open PEqualNP.CircuitLowerBounds

/-- A block consists of all row labels followed by all column labels. -/
def coordinatePosition {n m t : ℕ} : (Fin t × (Fin n ⊕ Fin m)) ≃ Fin (t * (n + m)) :=
  (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv

/-- Set one row wire and one column wire in each coordinate block. -/
def coordinateTensorInput {n m t : ℕ} (x : Fin t → Fin n) (y : Fin t → Fin m) : List Bool :=
  List.ofFn fun a : Fin (t * (n + m)) =>
    let p := coordinatePosition.symm a
    decide (p.2 = .inl (x p.1) ∨ p.2 = .inr (y p.1))

private theorem reads_fin_input {N : ℕ} (f g : Fin N → Bool) (S : Finset ℕ)
    (same : ∀ a : Fin N, a.val ∈ S → f a = g a) :
    ∀ i ∈ S, (List.ofFn f).getD i false = (List.ofFn g).getD i false := by
  intro i hi
  by_cases inside : i < N
  · simpa [List.getD_eq_getElem?_getD, inside] using same ⟨i, inside⟩ hi
  · simp [List.getD_eq_getElem?_getD, inside]

private theorem rank_uses_labels (K : Type*) [Field K] {n m : ℕ} (A : Fin n → Fin m → Bool)
    (D : Finset (Fin n ⊕ Fin m))
    (same : ∀ u v j k, (∀ q ∈ D,
      (q = .inl u ∨ q = .inr j) ↔ (q = .inl v ∨ q = .inr k)) → A u j = A v k) :
    2 * ((incidenceMatrix K A).rank - 1) ≤ D.card := by
  classical
  let L := (Finset.univ : Finset (Fin n)).filter fun i => Sum.inl i ∈ D
  let R := (Finset.univ : Finset (Fin m)).filter fun j => Sum.inr j ∈ D
  have rows : (incidenceMatrix K A).rank ≤ L.card + 1 := by
    apply rank_le_observed_rows
    intro u v hu hv j
    apply same
    intro a ha
    have eu : a ≠ .inl u := by rintro rfl; exact hu (by simpa [L] using ha)
    have ev : a ≠ .inl v := by rintro rfl; exact hv (by simpa [L] using ha)
    simp [eu, ev]
  have cols : (incidenceMatrix K A).rank ≤ R.card + 1 := by
    rw [← Matrix.rank_transpose]
    change (incidenceMatrix K (fun j i => A i j)).rank ≤ R.card + 1
    apply rank_le_observed_rows
    intro j k hj hk i
    apply same
    intro a ha
    have ej : a ≠ .inr j := by rintro rfl; exact hj (by simpa [R] using ha)
    have ek : a ≠ .inr k := by rintro rfl; exact hk (by simpa [R] using ha)
    simp [ej, ek]
  have subset : L.disjSum R ⊆ D := by
    intro a ha
    cases a with
    | inl i => simpa [L] using ha
    | inr j => simpa [R] using ha
  have count := Finset.card_le_card subset
  rw [Finset.card_disjSum] at count
  omega

private theorem tensor_one_coordinate {n m t : ℕ} (A : Fin n → Fin m → Bool)
    {u : Fin n} {v : Fin m} (accepted : A u v = true) (s : Fin t) (i : Fin n) (j : Fin m) :
    tensorPowerTable A t (Function.update (fun _ => u) s i) (Function.update (fun _ => v) s j) = A i j := by
  classical
  let rows := Function.update (fun _ : Fin t => u) s i
  let cols := Function.update (fun _ : Fin t => v) s j
  have eq : (∀ a, A (rows a) (cols a) = true) ↔ A i j = true := by
    constructor
    · exact fun h => by simpa [rows, cols] using h s
    · intro h a
      by_cases e : a = s
      · subst a; simpa [rows, cols] using h
      · simp [rows, cols, Function.update_of_ne e, accepted]
  change decide (∀ a, A (rows a) (cols a) = true) = A i j
  simp only [eq, Bool.decide_eq_true]

/-- In the coordinate encoding, a table of rank r needs at least 2(r−1)
observed input labels per copy in any fan-in-two circuit. -/
theorem coordinateTensor_circuit_rank_bound (K : Type*) [Field K] {n m : ℕ}
    (A : Fin n → Fin m → Bool) (t : ℕ) (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : ∀ (x : Fin t → Fin n) (y : Fin t → Fin m),
      C.eval (coordinateTensorInput x y) = tensorPowerTable A t x y) :
    t * (2 * ((incidenceMatrix K A).rank - 1)) ≤ C.size + 1 := by
  classical
  by_cases existsEntry : ∃ i j, A i j = true
  · obtain ⟨u, v, accepted⟩ := existsEntry
    obtain ⟨S, size, reads⟩ := PEqualNP.MetaComplexity.RepReads.needed (t * (n + m)) C.gates fan {C.output}
    let D (s : Fin t) := (Finset.univ : Finset (Fin n ⊕ Fin m)).filter fun q =>
      (coordinatePosition (s, q)).val ∈ S
    have same (x x' : Fin t → Fin n) (y y' : Fin t → Fin m)
        (h : ∀ s, ∀ q ∈ D s, (q = .inl (x s) ∨ q = .inr (y s)) ↔
          (q = .inl (x' s) ∨ q = .inr (y' s))) :
        tensorPowerTable A t x y = tensorPowerTable A t x' y' := by
      rw [← correct x y, ← correct x' y']
      apply reads _ _ (by simp [coordinateTensorInput]) (by simp [coordinateTensorInput])
        _ _ (Finset.mem_singleton_self _)
      apply reads_fin_input
      intro a ha
      let p := coordinatePosition.symm a
      have present : p.2 ∈ D p.1 := by simpa [D, p] using ha
      change decide (p.2 = .inl (x p.1) ∨ p.2 = .inr (y p.1)) =
        decide (p.2 = .inl (x' p.1) ∨ p.2 = .inr (y' p.1))
      simp only [h p.1 p.2 present]
    have each (s : Fin t) : 2 * ((incidenceMatrix K A).rank - 1) ≤ (D s).card := by
      apply rank_uses_labels K A (D s)
      intro i i' j j' agree
      rw [← tensor_one_coordinate A accepted s i j, ← tensor_one_coordinate A accepted s i' j']
      apply same
      intro a q hq
      by_cases eq : a = s
      · subst a; simpa using agree q hq
      · simp [Function.update_of_ne eq]
    let index (p : Σ _ : Fin t, Fin n ⊕ Fin m) := (coordinatePosition (p.1, p.2)).val
    have injective : Function.Injective index := by
      rintro ⟨s,q⟩ ⟨s',q'⟩ eq
      have e := coordinatePosition.injective (Fin.ext eq)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    let wires := Finset.univ.sigma D
    have included : wires.image index ⊆ S := by
      intro a ha
      obtain ⟨⟨s, q⟩, member, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp member).2).2
    have count := Finset.card_le_card included
    rw [Finset.card_image_of_injective _ injective] at count
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun s _ => each s)
    rw [Finset.card_singleton] at size
    calc
      t * (2 * ((incidenceMatrix K A).rank - 1)) =
          ∑ _ : Fin t, 2 * ((incidenceMatrix K A).rank - 1) := by simp
      _ ≤ ∑ s, (D s).card := bound
      _ = wires.card := (Finset.card_sigma _ _).symm
      _ ≤ S.card := count
      _ ≤ C.size + 1 := by simpa [Circuit.size, Nat.add_comm] using size
  · have zero : incidenceMatrix K A = 0 := by
      ext i j
      have h : A i j = false := Bool.eq_false_iff.mpr (fun e => existsEntry ⟨i,j,e⟩)
      simp [incidenceMatrix, h]
    simp [zero]

theorem Table6661853679.coordinate_twoCopy_lower_bound (C : Circuit)
    (fan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (correct : ∀ (x y : Fin 2 → Fin 6),
      C.eval (coordinateTensorInput x y) = tensorPowerTable Table6661853679.table 2 x y) :
    19 ≤ C.size := by
  have bound := coordinateTensor_circuit_rank_bound ℚ Table6661853679.table 2 C fan correct
  have rank : (incidenceMatrix ℚ Table6661853679.table).rank = 6 := by
    simpa only [tensorPowerTable_rank, pow_one] using (Table6661853679.tensorPower_rank_and_cover ℚ 1).1
  rw [rank] at bound
  omega

end PEqualNP.DiagonalRestriction

namespace PEqualNP.DiagonalRestriction.Table6661853679

open PEqualNP.CircuitLowerBounds

private def labels : List (Fin 6 ⊕ Fin 6) :=
  [.inl 0, .inl 1, .inl 2, .inl 3, .inl 4, .inl 5,
   .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]

private def block (i j : Fin 6) : List Bool :=
  labels.map (fun q => decide (q = .inl i ∨ q = .inr j))

private theorem blockOrder : List.ofFn (fun a : Fin 24 => (coordinatePosition (n := 6) (m := 6) (t := 2)).symm a) =
    labels.map (fun q => (0, q)) ++ labels.map (fun q => (1, q)) := by decide +kernel

private theorem twoBlocks (x y : Fin 2 → Fin 6) :
    coordinateTensorInput x y = block (x 0) (y 0) ++ block (x 1) (y 1) := by
  let mark (p : Fin 2 × (Fin 6 ⊕ Fin 6)) := decide (p.2 = .inl (x p.1) ∨ p.2 = .inr (y p.1))
  have order := congrArg (List.map mark) blockOrder
  simpa only [coordinateTensorInput, block, List.map_ofFn, List.map_append, List.map_map,
    Function.comp_def, mark] using order

private def single : Circuit := ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [16, 4]⟩,
    ⟨.or, [17, 13]⟩,
    ⟨.or, [18, 0]⟩,
    ⟨.or, [18, 6]⟩,
    ⟨.and, [20, 15]⟩,
    ⟨.or, [21, 8]⟩,
    ⟨.or, [16, 11]⟩,
    ⟨.and, [19, 23]⟩,
    ⟨.or, [24, 22]⟩], 25⟩

/-- Two copies of the fourteen-gate circuit followed by one AND gate. -/
def coordinateTwoCopyCircuit : Circuit := ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.or, [24, 10]⟩,
    ⟨.or, [26, 5]⟩,
    ⟨.and, [28, 4]⟩,
    ⟨.or, [29, 25]⟩,
    ⟨.or, [30, 0]⟩,
    ⟨.or, [30, 6]⟩,
    ⟨.and, [32, 27]⟩,
    ⟨.or, [33, 8]⟩,
    ⟨.or, [28, 11]⟩,
    ⟨.and, [31, 35]⟩,
    ⟨.or, [36, 34]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.or, [14, 19]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [38, 22]⟩,
    ⟨.or, [40, 17]⟩,
    ⟨.and, [42, 16]⟩,
    ⟨.or, [43, 39]⟩,
    ⟨.or, [44, 12]⟩,
    ⟨.or, [44, 18]⟩,
    ⟨.and, [46, 41]⟩,
    ⟨.or, [47, 20]⟩,
    ⟨.or, [42, 23]⟩,
    ⟨.and, [45, 49]⟩,
    ⟨.or, [50, 48]⟩,
    ⟨.and, [37, 51]⟩], 52⟩

private theorem single_correct : ∀ i j : Fin 6, single.eval (block i j) = table i j := by decide +kernel

open PEqualNP.MetaComplexity.Helpers

private def place (n offset start i : ℕ) : ℕ := if i < n then offset + i else start + (i - n)

private theorem place_injective {n offset start : ℕ} (fitted : offset + n ≤ start) :
    Function.Injective (place n offset start) := by
  intro i j eq
  unfold place at eq
  split_ifs at eq <;> omega

private def movedGate (f : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map f⟩

private theorem read_moved (f : ℕ → ℕ) (inj : Function.Injective f) (gs : List Gate) :
    ∀ x y : List Bool, (∀ i, y.getD (f i) false = x.getD i false) →
      (∀ d, f (x.length + d) = y.length + d) →
      ∀ i, (wiresFrom (gs.map (movedGate f)) y).getD (f i) false =
        (wiresFrom gs x).getD i false := by
  induction gs with
  | nil => intro x y same _; exact same
  | cons g gs ih =>
    intro x y same next
    let value := g.op.eval (g.inputs.map fun i => x.getD i false)
    have bit : (movedGate f g).op.eval ((movedGate f g).inputs.map fun i => y.getD i false) = value := by
      simp only [movedGate, List.map_map, Function.comp_def, same, value]
    change ∀ i, (wiresFrom (gs.map (movedGate f))
      (y ++ [(movedGate f g).op.eval ((movedGate f g).inputs.map fun i => y.getD i false)])).getD (f i) false =
      (wiresFrom gs (x ++ [value])).getD i false
    rw [bit]
    apply ih
    · intro i
      have cur : f x.length = y.length := by simpa using next 0
      have pos : f i = y.length ↔ i = x.length := by rw [← cur]; exact inj.eq_iff
      simp only [PEqualNP.MetaComplexity.RepReads.getD_snoc, pos, same]
    · intro d
      simpa [Nat.add_assoc] using next (1 + d)

private theorem read_middle (pre x post : List Bool) (i : ℕ) :
    ((pre ++ x) ++ post).getD (place x.length pre.length ((pre ++ x) ++ post).length i) false =
      x.getD i false := by
  by_cases hi : i < x.length
  · have inside : pre.length + i < (pre ++ x).length := by simp; omega
    rw [place, ite_eq_left hi, List.getD_append _ _ _ _ inside,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  · rw [place, ite_eq_right hi, List.getD_eq_default _ _ (Nat.le_add_right _ _),
      List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]

private theorem block_length (i j : Fin 6) : (block i j).length = 12 := by
  simp [block, labels]

private theorem combine (i j i' j' : Fin 6) :
    coordinateTwoCopyCircuit.eval (block i j ++ block i' j') =
      GateOp.and.eval [single.eval (block i j), single.eval (block i' j')] := by
  let x := block i j
  let y := block i' j'
  let f := place 12 0 24
  let g := place 12 12 38
  have hx : x.length = 12 := block_length _ _
  have hy : y.length = 12 := block_length _ _
  have num : single.gates.length = 14 := rfl
  let first := wiresFrom (single.gates.map (movedGate f)) (x ++ y)
  let second := wiresFrom (single.gates.map (movedGate g)) first
  have n₁ : first.length = 38 := by simp [first, length_wiresFrom, hx, hy, num]
  have n₂ : second.length = 52 := by simp [second, length_wiresFrom, n₁, num]
  have sim₁ := read_moved f (place_injective (by decide)) single.gates x (x ++ y)
    (fun a => by simpa [hx, hy, f] using read_middle [] x y a)
    (fun a => by simp only [hx, List.length_append, hy, f, place]; split_ifs <;> omega)
  have left : first.getD 37 false = single.eval x := sim₁ 25
  obtain ⟨extra, extend, n⟩ := wiresFrom_prefix (single.gates.map (movedGate f)) (x ++ y)
  change first = (x ++ y) ++ extra at extend
  have extra_len : extra.length = 14 := by simpa only [List.length_map, num] using n
  have sim₂ := read_moved g (place_injective (by decide)) single.gates y first
    (fun a => by rw [extend]; simpa [hx, hy, extra_len, g] using read_middle x y extra a)
    (fun a => by simp only [hy, n₁, g, place]; split_ifs <;> omega)
  have right : second.getD 51 false = single.eval y := sim₂ 25
  have earlier : second.getD 37 false = first.getD 37 false :=
    getD_wiresFrom _ _ _ (by omega)
  have schedule : coordinateTwoCopyCircuit.gates =
      single.gates.map (movedGate f) ++ single.gates.map (movedGate g) ++ [⟨.and, [37, 51]⟩] := by rfl
  change (wiresFrom coordinateTwoCopyCircuit.gates (x ++ y)).getD 52 false = _
  rw [schedule, PEqualNP.MetaComplexity.RepReads.wiresFrom_snoc, wiresFrom_append]
  change (second ++ [GateOp.and.eval [second.getD 37 false, second.getD 51 false]]).getD 52 false = _
  rw [PEqualNP.MetaComplexity.RepReads.getD_snoc, ite_eq_left n₂.symm, earlier, left, right]


/-- The coordinate representation uses twenty-four input wires and twenty-nine gates. -/
theorem coordinate_twoCopy_upper :
    PEqualNP.MetaComplexity.FanInTwo coordinateTwoCopyCircuit ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 24 coordinateTwoCopyCircuit ∧
    PEqualNP.NotBracket.notCount coordinateTwoCopyCircuit = 0 ∧
    coordinateTwoCopyCircuit.size = 29 ∧
    ∀ x y : Fin 2 → Fin 6, coordinateTwoCopyCircuit.eval (coordinateTensorInput x y) =
      tensorPowerTable table 2 x y := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, coordinateTwoCopyCircuit]
  · intro x y
    rw [twoBlocks, combine, single_correct, single_correct]
    cases h0 : table (x 0) (y 0) <;> cases h1 : table (x 1) (y 1) <;>
      simp [GateOp.eval, tensorPowerTable, Fin.forall_fin_two, h0, h1]

end PEqualNP.DiagonalRestriction.Table6661853679
