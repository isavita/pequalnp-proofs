import PEqualNP.Outside.L_clb_062

/-! Building a fan-in-two circuit from an integer rank that increases at every
output decrease. The construction uses one inversion per binary digit. -/
namespace PEqualNP.Methods.MarkovRank

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Outside.L_clb_062_aux

private abbrev Signal (n : ℕ) := (Fin n → Bool) → Bool

private def occurs {n : ℕ} (gs : List Gate) (s : Signal n) : Prop :=
  ∃ i < n + gs.length, ∀ x, (evalWires gs (List.ofFn x)).getD i false = s x

private def tracks {n : ℕ} (S : Set (Signal n)) (k : ℕ) : Prop :=
  ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧ notCount ⟨gs,0⟩ ≤ k ∧ ∀ s ∈ S, occurs gs s

private lemma retain {n k} {A B : Set (Signal n)} (a : tracks A k) (sub : B ⊆ A) :
    tracks B k := by
  obtain ⟨gs,hg,hn,hs⟩ := a
  exact ⟨gs,hg,hn,fun f hf => hs f (sub hf)⟩

private lemma realize_inputs {n} {A : Set (Signal n)} {gs : List Gate}
    (reads : ∀ s ∈ A, occurs gs s) (ds : List (Signal n)) (mem : ∀ f ∈ ds, f ∈ A) :
    ∃ wires : List ℕ, wires.length = ds.length ∧ ∀ x,
      wires.map (fun i => (evalWires gs (List.ofFn x)).getD i false) = ds.map (fun f => f x) := by
  induction ds with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons f ds ih =>
    obtain ⟨i,_,hi⟩ := reads f (mem f List.mem_cons_self)
    obtain ⟨ws,hlen,hws⟩ := ih (fun g h => mem g (List.mem_cons_of_mem _ h))
    exact ⟨i::ws,by simp [hlen],fun x => by simp only [List.map_cons,hi x,hws x]⟩

private def inversionCharge : GateOp → ℕ
  | .not => 1
  | _ => 0

private lemma extend {n k} {A : Set (Signal n)} (a : tracks A k) (op : GateOp)
    (valid : op = .and ∨ op = .or ∨ op = .not) (ds : List (Signal n)) (len : ds.length ≤ 2)
    (mem : ∀ s ∈ ds, s ∈ A) (f : Signal n) (value : ∀ x, op.eval (ds.map (fun s => s x)) = f x) :
    tracks (insert f A) (k + inversionCharge op) := by
  obtain ⟨gs,legal,budget,reads⟩ := a
  obtain ⟨ws,hw,hs⟩ := realize_inputs reads ds mem
  let g : Gate := ⟨op,ws⟩
  refine ⟨gs ++ [g], ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact legal u h
    · have e : u = g := List.mem_singleton.mp h
      subst u
      exact ⟨valid, hw.le.trans len⟩
  · simp only [notCount,List.filter_append,List.length_append] at budget ⊢
    cases op <;> simpa [g,inversionCharge] using budget
  · intro s h
    rcases Set.mem_insert_iff.mp h with rfl | old
    · refine ⟨n+gs.length, by simp, fun x => ?_⟩
      have hv := evalWires_snoc_last gs g (List.ofFn x)
      rw [List.length_ofFn] at hv
      exact hv.trans ((congrArg op.eval (hs x)).trans (value x))
    · obtain ⟨i,hi,val⟩ := reads s old
      refine ⟨i,by simp; omega,fun x => ?_⟩
      exact (evalWires_snoc_old gs g (List.ofFn x) (by simpa using hi)).trans (val x)

private inductive Positive {n : ℕ} (S : Set (Signal n)) : Signal n → Prop where
  | input {f} (h : f ∈ S) : Positive S f
  | const (b : Bool) : Positive S (fun _ => b)
  | conj {f g} : Positive S f → Positive S g → Positive S (fun x => f x && g x)
  | disj {f g} : Positive S f → Positive S g → Positive S (fun x => f x || g x)

private lemma combining {n k} {S : Set (Signal n)} {f g : Signal n}
    (op : GateOp) (hop : op = .and ∨ op = .or)
    (lhs : ∀ {A}, S ⊆ A → tracks A k → tracks (insert f A) k)
    (rhs : ∀ {A}, S ⊆ A → tracks A k → tracks (insert g A) k)
    {A} (sub : S ⊆ A) (old : tracks A k) :
    tracks (insert (fun x => op.eval [f x,g x]) A) k := by
  have first := lhs sub old
  have second := rhs (sub.trans (Set.subset_insert _ _)) first
  have result := extend second op (hop.imp_right Or.inl) [f,g] (by simp)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> simp) (fun x => op.eval [f x,g x]) (by simp)
  have keep : insert (fun x => op.eval [f x,g x]) A ⊆
      insert (fun x => op.eval [f x,g x]) (insert g (insert f A)) :=
    Set.insert_subset_insert ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  rcases hop with rfl | rfl <;> exact retain (by simpa [inversionCharge] using result) keep

private lemma Positive.compile {n k} {S : Set (Signal n)} {f : Signal n}
    (h : Positive S f) : ∀ {A}, S ⊆ A → tracks A k → tracks (insert f A) k := by
  induction h with
  | input hs => intro A sub old; simpa [Set.insert_eq_of_mem (sub hs)] using old
  | const b =>
    intro A sub old
    cases b
    · simpa [inversionCharge] using extend old .or (.inr (.inl rfl)) [] (by simp) (by simp)
        (fun _ => false) (by intro; rfl)
    · simpa [inversionCharge] using extend old .and (.inl rfl) [] (by simp) (by simp)
        (fun _ => true) (by intro; rfl)
  | @conj f g _ _ ih jh =>
    intro A sub old
    simpa [GateOp.eval] using combining (f := f) (g := g) .and (.inl rfl) ih jh sub old
  | @disj f g _ _ ih jh =>
    intro A sub old
    simpa [GateOp.eval] using combining (f := f) (g := g) .or (.inr rfl) ih jh sub old

private def FeaturesLE {n : ℕ} (xs : List (Signal n)) (x y : Fin n → Bool) : Prop :=
  ∀ s ∈ xs, s x = true → s y = true

private lemma Positive.all {n} {S : Set (Signal n)} (xs : List (Signal n))
    (ok : ∀ f ∈ xs, Positive S f) : Positive S (fun x => xs.all (fun s => s x)) := by
  induction xs with
  | nil => exact .const true
  | cons s ss ih => exact .conj (ok _ List.mem_cons_self) (ih fun f hf => ok _ (List.mem_cons_of_mem _ hf))

private lemma Positive.any {n} {S : Set (Signal n)} (xs : List (Signal n))
    (ok : ∀ f ∈ xs, Positive S f) : Positive S (fun x => xs.any (fun s => s x)) := by
  induction xs with
  | nil => exact .const false
  | cons s ss ih => exact .disj (ok _ List.mem_cons_self) (ih fun f hf => ok _ (List.mem_cons_of_mem _ hf))

private lemma positive_of_order {n} (xs : List (Signal n)) (f : Signal n)
    (respects : ∀ x y, FeaturesLE xs x y → f x = true → f y = true) :
    Positive (n := n) {s | s ∈ xs} f := by
  classical
  let yes := (Finset.univ : Finset (Fin n → Bool)).toList.filter f
  let clause (y : Fin n → Bool) (x : Fin n → Bool) := (xs.filter (fun s => s y)).all (fun s => s x)
  have clauseOK (y) : Positive (n := n) {s | s ∈ xs} (clause y) :=
    Positive.all _ (fun s hs => .input (List.mem_filter.mp hs).1)
  have test (x y) : clause y x = true ↔ FeaturesLE xs y x := by
    simp only [clause,List.all_eq_true,List.mem_filter,FeaturesLE]
    exact ⟨fun h s hs hy => h s ⟨hs,hy⟩,fun h s v => h s v.1 v.2⟩
  have rep : f = (fun x => (yes.map clause).any (fun s => s x)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,List.mem_map]
    constructor
    · intro good
      exact ⟨clause x,⟨x,by simp [yes,good],rfl⟩,(test _ _).mpr (fun _ _ h => h)⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,hit⟩
      exact respects y x ((test _ _).mp hit) ((List.mem_filter.mp hy).2)
  rw [rep]
  exact Positive.any _ (by rintro s hs; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hs; exact clauseOK y)

private lemma rank_wires {n : ℕ} (width : ℕ) (rank : (Fin n → Bool) → ℕ)
    (mono : Monotone rank) (cap : ∀ x, rank x < 2^width) :
    ∃ xs : List (Signal n), tracks (n := n) {s | s ∈ xs} width ∧
      ∀ x y, FeaturesLE xs x y → x ≤ y ∧ rank x = rank y := by
  induction width generalizing rank with
  | zero =>
    let xs : List (Signal n) := List.ofFn fun i : Fin n => fun x => x i
    refine ⟨xs,⟨[],by simp [FanInTwo],by simp [notCount],?_⟩,?_⟩
    · intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show f ∈ xs from hf)
      refine ⟨i.val,by simp,fun x => ?_⟩
      simp [evalWires,List.getD,i.isLt]
    · intro x y h
      refine ⟨fun i => Bool.le_iff_imp.mpr (h (fun v => v i)
        (List.mem_ofFn.mpr ⟨i,rfl⟩)),?_⟩
      have hx := cap x
      have hy := cap y
      simp only [pow_zero] at hx hy
      omega
  | succ w ih =>
    obtain ⟨xs,initial,reflects⟩ := ih (fun x => rank x / 2)
      (fun _ _ h => Nat.div_le_div_right (mono h)) (fun x => by
        have bound := cap x
        rw [pow_succ] at bound
        omega)
    let bit : Signal n := fun x => decide (rank x % 2 = 1)
    let nbit : Signal n := fun x => !bit x
    have ordered (x y) (h : FeaturesLE xs x y) (hx : bit x = true) : bit y = true := by
      obtain ⟨xy,eq⟩ := reflects x y h
      have up := mono xy
      change decide (rank x % 2 = 1) = true at hx
      change decide (rank y % 2 = 1) = true
      simp only [decide_eq_true_eq] at hx ⊢
      omega
    have pos := (positive_of_order xs bit ordered).compile (Set.Subset.rfl) initial
    have neg := extend pos .not (.inr (.inr rfl)) [bit] (by simp)
      (by intro s hs; obtain rfl := List.mem_singleton.mp hs; exact Set.mem_insert _ _)
      nbit (by intro; rfl)
    refine ⟨nbit::xs, retain (by simpa [inversionCharge] using neg) ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | old
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ old)
    · intro x y h
      have rest : FeaturesLE xs x y := fun s hs => h s (List.mem_cons_of_mem _ hs)
      obtain ⟨xy,eq⟩ := reflects x y rest
      refine ⟨xy,?_⟩
      have up := mono xy
      have check := h nbit List.mem_cons_self
      simp only [nbit,bit,Bool.not_eq_true',decide_eq_false_iff_not] at check
      omega

/-- A monotone rank bounded by D which increases at every output decrease gives
a fan-in-two circuit with at most the ceiling of log base two of D+1 inversions. -/
theorem circuit_of_rank {n D : ℕ} (f : (Fin n → Bool) → Bool) (rank : (Fin n → Bool) → ℕ)
    (mono : Monotone rank) (cap : ∀ x, rank x ≤ D)
    (drop : ∀ x y, x ≤ y → f x = true → f y = false → rank x < rank y) :
    ∃ C : Circuit, FanInTwo C ∧ notCount C ≤ Nat.clog 2 (D+1) ∧
      ∀ x, C.eval (List.ofFn x) = f x := by
  obtain ⟨xs,ready,reflects⟩ := rank_wires (Nat.clog 2 (D+1)) rank mono (fun x =>
    (Nat.lt_succ_of_le (cap x)).trans_le (Nat.le_pow_clog (by decide) (D+1)))
  have order (x y) (h : FeaturesLE xs x y) (fx : f x = true) : f y = true := by
    obtain ⟨xy,eq⟩ := reflects x y h
    cases fy : f y with
    | true => rfl
    | false => exact ((Nat.ne_of_lt (drop x y xy fx fy)) eq).elim
  obtain ⟨gs,legal,count,reads⟩ := (positive_of_order xs f order).compile Set.Subset.rfl ready
  obtain ⟨i,_,val⟩ := reads f (Set.mem_insert _ _)
  exact ⟨⟨gs,i⟩,legal,count,val⟩

#print axioms circuit_of_rank
end PEqualNP.Methods.MarkovRank
