import GridTiles

namespace PEqualNP.Outside.V_meta_124687__k15.Tight

/-- Some wire on the positive input is true and on the negative input is false. -/
def distinguishes (s : Finset ℕ) (i j : ℕ) : Bool :=
  (s.sort (· ≤ ·)).any (fun w => w.testBit i && !(w.testBit j))

private lemma sep_of_tree {m x i j : ℕ} {s : Finset ℕ} (tree : Tree (bopM m) s x)
    (hp : x.testBit i = true) (hn : x.testBit j = false) : distinguishes s i j = true := by
  obtain ⟨tiles⟩ := tiles_exist tree
  obtain ⟨w, ⟨row, col⟩, _⟩ := tiles.cell hp hn
  exact List.any_eq_true.mpr ⟨w, (Finset.mem_sort (· ≤ ·)).mpr (tiles.row_ok row).1, by
    simp [(tiles.row_ok row).2, (tiles.col_ok col).2]⟩

private lemma leaf_value {m x : ℕ} {s : Finset ℕ} (t : Tree (bopM m) s x) (i : ℕ) :
    ∃ w ∈ s, w.testBit i = x.testBit i := by
  induction t with
  | leaf w => exact ⟨w, by simp, rfl⟩
  | @node L R a b z left right disjoint hop ihL ihR =>
      obtain ⟨u, hu, eu⟩ := ihL
      obtain ⟨v, hv, ev⟩ := ihR
      have ops := (Finset.mem_filter.mp hop).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ops
      rcases ops with rfl | rfl
      · cases h : a.testBit i with
        | false => exact ⟨u, Finset.mem_union_left _ hu, by simp [eu, h]⟩
        | true => exact ⟨v, Finset.mem_union_right _ hv, by simp [ev, h]⟩
      · cases h : a.testBit i with
        | true => exact ⟨u, Finset.mem_union_left _ hu, by simp [eu, h]⟩
        | false => exact ⟨v, Finset.mem_union_right _ hv, by simp [ev, h]⟩

private lemma leaf_set_nonempty {m x : ℕ} {s : Finset ℕ} (tree : Tree (bopM m) s x) : s.Nonempty := by
  obtain ⟨w, hw, _⟩ := leaf_value tree 0
  exact ⟨w, hw⟩

def observes (z : ℕ) (positive negative : List ℕ) : Prop :=
  (∀ i ∈ positive, z.testBit i = true) ∧ (∀ j ∈ negative, z.testBit j = false)

def compatible (s : Finset ℕ) (positive negative : List ℕ) : Bool :=
  positive.all (fun i => (s.sort (· ≤ ·)).any (fun w => w.testBit i)) &&
  negative.all (fun j => (s.sort (· ≤ ·)).any (fun w => !(w.testBit j))) &&
  positive.all (fun i => negative.all (fun j => distinguishes s i j))

private lemma compatible_of_tree {m z : ℕ} {s : Finset ℕ} {p n : List ℕ}
    (tree : Tree (bopM m) s z) (obs : observes z p n) : compatible s p n = true := by
  simp only [compatible, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Finset.mem_sort, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, fun i hi j hj => sep_of_tree tree (obs.1 i hi) (obs.2 j hj)⟩
  · intro i hi
    obtain ⟨w, hw, eq⟩ := leaf_value tree i
    exact ⟨w, hw, eq.trans (obs.1 i hi)⟩
  · intro j hj
    obtain ⟨w, hw, eq⟩ := leaf_value tree j
    exact ⟨w, hw, eq.trans (obs.2 j hj)⟩

def forcedNeg (other : Finset ℕ) (p n : List ℕ) : List ℕ :=
  n.filter fun j => !(p.all (fun i => distinguishes other i j))

def forcedPos (other : Finset ℕ) (p n : List ℕ) : List ℕ :=
  p.filter fun i => !(n.all (fun j => distinguishes other i j))

private def anySubset (s : Finset ℕ) (test : Finset ℕ → Bool) : Bool :=
  ((s.sort (· ≤ ·)).sublists.map List.toFinset).any test

private theorem subset_contains {l s : Finset ℕ} (h : l ⊆ s) :
    l ∈ ((s.sort (· ≤ ·)).sublists.map List.toFinset) := by
  let xs := (s.sort (· ≤ ·)).filter (· ∈ l)
  refine List.mem_map.mpr ⟨xs, List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext w
  simp only [xs, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
  exact ⟨And.right, fun hw => ⟨h hw, hw⟩⟩

/-- A read-once binary monotone formula must admit a disjoint division of its
leaves at its last gate. An AND forces all positive inputs on both sides. If
one side cannot distinguish a negative input from every positive input, the
other side must account for it. OR gives the dual division. -/
def passesSplits : ℕ → Finset ℕ → List ℕ → List ℕ → Bool
  | 0, s, p, n => compatible s p n
  | depth + 1, s, p, n =>
    compatible s p n && (decide (s.card ≤ 1) || anySubset s fun l =>
      let r := s \ l
      decide (l.Nonempty ∧ r.Nonempty) &&
        ((passesSplits depth l p (forcedNeg r p n) &&
          passesSplits depth r p (forcedNeg l p n)) ||
         (passesSplits depth l (forcedPos r p n) n &&
          passesSplits depth r (forcedPos l p n) n)))

private lemma forced_neg_sound {m a b : ℕ} {R : Finset ℕ} {p n : List ℕ}
    (right : Tree (bopM m) R b) (obs : observes (a &&& b) p n) :
    observes a p (forcedNeg R p n) := by
  have hp (i) (hi : i ∈ p) : a.testBit i = true ∧ b.testBit i = true := by
    simpa only [Nat.testBit_land, Bool.and_eq_true] using obs.1 i hi
  refine ⟨fun i hi => (hp i hi).1, ?_⟩
  intro j hj
  have hj' := List.mem_filter.mp hj
  cases ea : a.testBit j with
  | false => rfl
  | true =>
    have eb : b.testBit j = false := by simpa [Nat.testBit_land, ea] using obs.2 j hj'.1
    have eq : p.all (fun i => distinguishes R i j) = true :=
      List.all_eq_true.mpr (fun i hi => sep_of_tree right (hp i hi).2 eb)
    simp [eq] at hj'

private lemma forced_pos_sound {m a b : ℕ} {R : Finset ℕ} {p n : List ℕ}
    (right : Tree (bopM m) R b) (obs : observes (a ||| b) p n) :
    observes a (forcedPos R p n) n := by
  have hn (j) (hj : j ∈ n) : a.testBit j = false ∧ b.testBit j = false := by
    simpa only [Nat.testBit_lor, Bool.or_eq_false_iff] using obs.2 j hj
  refine ⟨?_, fun j hj => (hn j hj).1⟩
  intro i hi
  have hi' := List.mem_filter.mp hi
  cases ea : a.testBit i with
  | true => rfl
  | false =>
    have eb : b.testBit i = true := by simpa [Nat.testBit_lor, ea] using obs.1 i hi'.1
    have eq : n.all (fun j => distinguishes R i j) = true :=
      List.all_eq_true.mpr (fun j hj => sep_of_tree right eb (hn j hj).2)
    simp [eq] at hi'

theorem passesSplits_of_tree {m z : ℕ} {s : Finset ℕ} {p n : List ℕ}
    (tree : Tree (bopM m) s z) (obs : observes z p n) (depth : ℕ) :
    passesSplits depth s p n = true := by
  induction depth generalizing s z p n with
  | zero => exact compatible_of_tree tree obs
  | succ depth ih =>
    simp only [passesSplits, Bool.and_eq_true]
    refine ⟨compatible_of_tree tree obs, ?_⟩
    cases tree with
    | leaf w => simp
    | @node L R a b z left right disjoint hop =>
      rw [Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨L, subset_contains Finset.subset_union_left, ?_⟩
      have diff : (L ∪ R) \ L = R := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.disjoint_left] at *
        grind
      simp only [diff, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨⟨leaf_set_nonempty left, leaf_set_nonempty right⟩, ?_⟩
      have ops := (Finset.mem_filter.mp hop).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ops
      rcases ops with rfl | rfl
      · left
        exact ⟨ih left (forced_neg_sound right obs),
          ih right (forced_neg_sound left (Nat.and_comm a b ▸ obs))⟩
      · right
        exact ⟨ih left (forced_pos_sound right obs),
          ih right (forced_pos_sound left (Nat.or_comm a b ▸ obs))⟩

theorem rule_out_split {m z nu k : ℕ} {s : Finset ℕ} {zs : List ℕ} (p n : List ℕ) (depth : ℕ)
    (tight : s.card = k + 1) (obs : observes z p n)
    (reject : passesSplits depth s p n = false) :
    ¬ (zs.length ≤ k ∧ liveTrace (bopM m) (uopM m) z nu zs s) := by
  rintro ⟨length, trace⟩
  have run := of_trace trace
  have less := live_card run
  have size : s.card = zs.length + 1 := by omega
  rw [passesSplits_of_tree (tree_of_live run size) obs] at reject
  contradiction

end PEqualNP.Outside.V_meta_124687__k15.Tight
