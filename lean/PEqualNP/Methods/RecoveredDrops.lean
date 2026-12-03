import PEqualNP.Outside.L_clb_062

/-! Counting decreases followed by a return to acceptance on an increasing chain.
For conjunction, these counts add between any two fixed accepting endpoints. -/

namespace PEqualNP.Methods.RecoveredDrops

/-- An increasing input chain with `k` disjoint true–false–true segments,
starting at `a` and finishing at `b`. -/
inductive Returns {α : Type*} [Preorder α] (f : α → Bool) : ℕ → α → α → Prop
  | base {a b} (ab : a ≤ b) (fa : f a = true) (fb : f b = true) : Returns f 0 a b
  | step {k a u v w} (prior : Returns f k a u) (uv : u ≤ v) (vw : v ≤ w)
      (fv : f v = false) (fw : f w = true) : Returns f (k+1) a w

namespace Returns

variable {α β : Type*} [Preorder α] [Preorder β]
variable {f : α → Bool} {g : β → Bool}

theorem first {k a b} (h : Returns f k a b) : f a = true := by
  induction h with
  | base _ ha _ => exact ha
  | step _ _ _ _ _ ih => exact ih

theorem last {k a b} (h : Returns f k a b) : f b = true := by
  cases h with
  | base _ _ hb => exact hb
  | step _ _ _ _ hb => exact hb

theorem extend {k a b b'} (h : Returns f k a b) (bb' : b ≤ b') (hb' : f b' = true) :
    Returns f k a b' := by
  cases h with
  | base ab ha _ => exact .base (ab.trans bb') ha hb'
  | step p uv vb hv _ => exact .step p uv (vb.trans bb') hv hb'

theorem append {i j a b c} (p : Returns f i a b) (q : Returns f j b c) :
    Returns f (i+j) a c := by
  induction q with
  | base bc _ hc => exact p.extend bc hc
  | step _ uv vw fv fw ih => exact .step (ih p) uv vw fv fw

theorem map {k a b} (h : Returns f k a b) (φ : α → β) (hm : Monotone φ)
    (hf : ∀ x, g (φ x) = f x) : Returns g k (φ a) (φ b) := by
  induction h with
  | base ab fa fb => exact .base (hm ab) ((hf _).trans fa) ((hf _).trans fb)
  | step _ uv vw fv fw ih => exact .step ih (hm uv) (hm vw) ((hf _).trans fv) ((hf _).trans fw)

end Returns

/-- Two predicates on independent ordered inputs, accepting when both accept. -/
def both {α β : Type*} (f : α → Bool) (g : β → Bool) (p : α × β) : Bool :=
  f p.1 && g p.2

/-- A product admits exactly the recovered-drop counts obtained by adding counts
from its two factors between their respective endpoints. -/
theorem returns_product_iff {α β : Type*} [Preorder α] [Preorder β]
    {f : α → Bool} {g : β → Bool} {p q : α × β} {k : ℕ} :
    Returns (both f g) k p q ↔
      ∃ i j, i+j=k ∧ Returns f i p.1 q.1 ∧ Returns g j p.2 q.2 := by
  constructor
  · intro h
    induction h with
    | @base a b ab fa fb =>
      obtain ⟨fx,gx⟩ : f a.1 = true ∧ g a.2 = true := by simpa [both] using fa
      obtain ⟨fy,gy⟩ : f b.1 = true ∧ g b.2 = true := by simpa [both] using fb
      exact ⟨0,0,rfl,.base ab.1 fx fy,.base ab.2 gx gy⟩
    | @step k a u v w _ uv vw fv fw ih =>
      obtain ⟨i,j,ij,hf,hg⟩ := ih
      obtain ⟨fw₁,fw₂⟩ : f w.1 = true ∧ g w.2 = true := by simpa [both] using fw
      cases rejected : f v.1 with
      | false =>
        exact ⟨i+1,j,by omega,.step hf uv.1 vw.1 rejected fw₁,
          hg.extend (uv.2.trans vw.2) fw₂⟩
      | true =>
        have gv : g v.2 = false := by simpa [both,rejected] using fv
        exact ⟨i,j+1,by omega,hf.extend (uv.1.trans vw.1) fw₁,
          .step hg uv.2 vw.2 gv fw₂⟩
  · rintro ⟨i,j,rfl,hf,hg⟩
    have left := hf.map (g := both f g) (fun a => (a,p.2))
      (fun _ _ h => show (_,_) ≤ (_,_) from ⟨h,le_rfl⟩) (fun _ => by simp [both,hg.first])
    have right := hg.map (g := both f g) (fun b => (q.1,b))
      (fun _ _ h => show (_,_) ≤ (_,_) from ⟨le_rfl,h⟩) (fun _ => by simp [both,hf.last])
    exact left.append right

/-- Conjunction of a finite family. -/
def allCopies {α : Type*} {t : ℕ} (f : α → Bool) (x : Fin t → α) : Bool :=
  decide (∀ i, f (x i) = true)

/-- Repeating a block `t` times yields `t * d` recovered drops. -/
theorem returns_power {α : Type*} [Preorder α] {f : α → Bool} {a b : α} {d : ℕ}
    (h : Returns f d a b) (t : ℕ) :
    Returns (allCopies (t := t) f) (t*d) (fun _ => a) (fun _ => b) := by
  induction t with
  | zero =>
    rw [Nat.zero_mul]
    exact .base (fun i => Fin.elim0 i) (by simp [allCopies]) (by simp [allCopies])
  | succ t ih =>
    let join (x : α × (Fin t → α)) : Fin (t+1) → α := Fin.cons x.1 x.2
    have mono : Monotone join := by
      intro p q pq i
      exact Fin.cases (by simpa [join] using pq.1)
        (fun j => by simpa [join] using pq.2 j) i
    have compatible (x : α × (Fin t → α)) :
        allCopies f (join x) = both f (allCopies f) x := by
      apply Bool.eq_iff_iff.mpr
      simp [both,allCopies,join,Fin.forall_fin_succ]
    have paired := (returns_product_iff (f := f) (g := allCopies f)
      (p := (a, fun _ : Fin t => a)) (q := (b, fun _ : Fin t => b))).mpr ⟨d,t*d,rfl,h,ih⟩
    have joined := paired.map join mono compatible
    have same (u : α) : join (u,fun _ => u) = fun _ => u := by
      funext i
      exact Fin.cases (by rfl) (fun _ => rfl) i
    rw [same,same] at joined
    simpa [Nat.succ_mul,Nat.add_comm] using joined

/-- A strictly increasing integer rank gains at least two for every recovered drop. -/
theorem rank_bound {α : Type*} [PartialOrder α] {f : α → Bool} {d : ℕ} {a b : α}
    (h : Returns f d a b) (rank : α → ℕ) (strict : StrictMono rank) :
    rank a + 2*d ≤ rank b := by
  induction h with
  | base ab _ _ => simpa using strict.monotone ab
  | @step k a u v w h uv vw fv fw ih =>
    have fu := h.last
    have up := strict (lt_of_le_of_ne uv (fun eq => by rw [eq,fv] at fu; contradiction))
    have down := strict (lt_of_le_of_ne vw (fun eq => by rw [eq,fw] at fv; contradiction))
    omega

/-- An upper bound on recovered drops in one block multiplies by the number of copies. -/
theorem returns_power_le {α : Type*} [Preorder α] {f : α → Bool} {D : ℕ}
    (cap : ∀ {k a b}, Returns f k a b → k ≤ D) (t : ℕ)
    {k : ℕ} {a b : Fin t → α} (h : Returns (allCopies f) k a b) : k ≤ t*D := by
  induction t generalizing k with
  | zero =>
    cases h with
    | base => simp
    | step _ _ _ reject _ => simp [allCopies] at reject
  | succ t ih =>
    let split (v : Fin (t+1) → α) : α × (Fin t → α) := (v 0, fun i => v i.succ)
    have mono : Monotone split := fun _ _ p => ⟨p 0,fun i => p i.succ⟩
    have compat (v : Fin (t+1) → α) : both f (allCopies f) (split v) = allCopies f v := by
      apply Bool.eq_iff_iff.mpr
      simp [both,allCopies,split,Fin.forall_fin_succ]
    obtain ⟨i,j,ij,first,rest⟩ := returns_product_iff.mp (h.map split mono compat)
    have one := cap first
    have tail := ih rest
    rw [Nat.succ_mul]
    omega

/-- The largest recovered-drop count for a tensor power is exactly the number
of copies times the largest recovered-drop count in one factor. -/
theorem greatest_power {α : Type*} [Preorder α] {f : α → Bool} {D : ℕ}
    (best : IsGreatest {d : ℕ | ∃ a b, Returns f d a b} D) (t : ℕ) :
    IsGreatest {d : ℕ | ∃ a b : Fin t → α, Returns (allCopies f) d a b} (t*D) := by
  obtain ⟨⟨a,b,h⟩,cap⟩ := best
  exact ⟨⟨_,_,returns_power h t⟩,fun _ ⟨_,_,hc⟩ =>
    returns_power_le (fun {k x y} hp => cap (show k ∈ {d : ℕ | ∃ a b, Returns f d a b} from ⟨x,y,hp⟩)) t hc⟩

private theorem rows {α : Type*} [Preorder α] {f : α → Bool} {d : ℕ} {a b : α}
    (h : Returns f d a b) :
    ∃ path : ℕ → α, Monotone path ∧ (∀ s, path s ≤ b) ∧
      (∀ i ≤ d, f (path (2*i)) = true) ∧ (∀ i < d, f (path (2*i+1)) = false) := by
  induction h with
  | @base a b ab fa fb =>
    exact ⟨fun _ => b,fun _ _ _ => le_rfl,fun _ => le_rfl,fun _ _ => fb,by omega⟩
  | @step d a u v w _ uv vw fv fw ih =>
    obtain ⟨p,mono,top,yes,no⟩ := ih
    let r s := if s ≤ 2*d then p s else if s ≤ 2*d+1 then v else w
    have rises : Monotone r := by
      intro s t st
      simp only [r]
      split_ifs <;> first | apply mono st | exact (top _).trans (uv.trans vw) |
        exact (top _).trans uv | exact vw | exact le_rfl | omega
    refine ⟨r,rises,?_,?_,?_⟩
    · intro s
      simp only [r]
      split_ifs <;> first | exact (top _).trans (uv.trans vw) | exact vw | exact le_rfl
    · intro i hi
      by_cases old : i ≤ d
      · simpa [r,show 2*i ≤ 2*d by omega] using yes i old
      · simpa [r,show ¬2*i ≤ 2*d by omega,show ¬2*i ≤ 2*d+1 by omega] using fw
    · intro i hi
      by_cases old : i < d
      · simpa [r,show 2*i+1 ≤ 2*d by omega] using no i old
      · simpa [r,show ¬2*i+1 ≤ 2*d by omega,show 2*i+1 ≤ 2*d+1 by omega] using fv

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.Outside.L_clb_062_aux

private theorem path_not_count {α : Type*} [Preorder α] {f : α → Bool} {L m n : ℕ}
    (p : ℕ → α) (mono : Monotone p) (room : ∀ i : Fin m, 2*i.val < L)
    (yes : ∀ i : Fin m, f (p (2*i.val)) = true)
    (no : ∀ i : Fin m, f (p (2*i.val+1)) = false)
    (encode : α → Fin n → Bool) (hm : Monotone encode) (C : Circuit) (legal : FanInTwo C)
    (computes : ∀ x, C.eval (List.ofFn (encode x)) = f x) :
    m+1 ≤ 2 ^ notCount C := by
  let xs (s : Fin (L+1)) := List.ofFn (encode (p s.val))
  have lengths (s : Fin (L+1)) : (xs s).length = n := by simp [xs]
  have rises (s : Fin L) (w : ℕ) (hw : w < n) :
      (xs s.castSucc).getD w false = true → (xs s.succ).getD w false = true := by
    have step := hm (mono (Nat.le_succ s.val)) ⟨w,hw⟩
    simpa [xs,List.getD,List.getElem?_eq_getElem,hw] using Bool.le_iff_imp.mp step
  have legal' : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := legal
  have bound := markov_drops_bound xs lengths rises C.gates legal'
  let times (i : Fin m) : Fin L := ⟨2*i.val,room i⟩
  have inj : Function.Injective times := by
    intro i j h
    exact Fin.ext (by have e := congrArg Fin.val h; change 2*i.val=2*j.val at e; omega)
  have inside : Finset.univ.image times ⊆ drops (I := n) xs C.gates := by
    intro k mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    have y : C.eval (xs (times i).castSucc) = true :=
      (computes (p (2*i.val))).trans (yes i)
    have z : C.eval (xs (times i).succ) = false :=
      (computes (p (2*i.val+1))).trans (no i)
    have valid : C.output < n+C.gates.length := by
      by_contra! gone
      have off : (evalWires C.gates (xs (times i).castSucc)).length ≤ C.output := by
        rwa [evalWires_length,lengths]
      exact Bool.noConfusion (y.symm.trans (getD_of_le _ false off))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.output,valid,y,z⟩
  have many := Finset.card_le_card inside
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at many
  change _ ≤ 2 ^ notCount C at bound
  omega

/-- A chain forces at least `ceil(log₂(d+1))` NOT gates for any monotone
encoding of its inputs into Boolean wires. -/
theorem not_count {α : Type*} [Preorder α] {f : α → Bool} {d n : ℕ} {a b : α}
    (h : Returns f d a b) (encode : α → Fin n → Bool) (hm : Monotone encode)
    (C : Circuit) (legal : FanInTwo C) (computes : ∀ x, C.eval (List.ofFn (encode x)) = f x) :
    d+1 ≤ 2 ^ notCount C := by
  obtain ⟨p,mono,_,yes,no⟩ := rows h
  exact path_not_count (L := 2*d) p mono (fun i => by omega)
    (fun i => yes i.val (by omega)) (fun i => no i.val i.isLt) encode hm C legal computes

/-- A rejection above the last accepting endpoint adds one final decrease. -/
theorem not_count_with_last {α : Type*} [Preorder α] {f : α → Bool} {d n : ℕ} {a b c : α}
    (h : Returns f d a b) (bc : b ≤ c) (fc : f c = false)
    (encode : α → Fin n → Bool) (hm : Monotone encode)
    (C : Circuit) (legal : FanInTwo C) (computes : ∀ x, C.eval (List.ofFn (encode x)) = f x) :
    d+2 ≤ 2 ^ notCount C := by
  obtain ⟨p,mono,cap,yes,no⟩ := rows h
  let q (i : ℕ) := if i ≤ 2*d then p i else c
  have rises : Monotone q := by
    intro i j ij
    simp only [q]
    split_ifs <;> first | exact mono ij | exact (cap _).trans bc | exact le_rfl | omega
  apply path_not_count (m := d+1) (L := 2*d+1) q rises (fun i => by omega) _ _ encode hm C legal computes
  · intro i
    simpa [q,show 2*i.val ≤ 2*d by omega] using yes i.val (by omega)
  · intro i
    by_cases earlier : i.val < d
    · simpa [q,show 2*i.val+1 ≤ 2*d by omega] using no i.val earlier
    · simpa [q,show ¬2*i.val+1 ≤ 2*d by omega] using fc

end PEqualNP.Methods.RecoveredDrops
