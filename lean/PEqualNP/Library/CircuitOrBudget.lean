import PEqualNP.Library.CircuitInputRestriction
import PEqualNP.Library.OrGateSynthesis

/-!
# The shared OR cost of the signals between AND gates

Each word records a wire on a finite set of input samples. Cut the circuit at
all AND gates. Their output words and the original input words can be supplied
as sources to a single OR network. The operands of every cut and the original
output must then be jointly available within the original OR gate count.
-/

namespace PEqualNP.CircuitOrBudget
open CircuitLowerBounds MetaComplexity CircuitInputRestriction OrGateSynthesis
open Finset

variable {width : Nat}

/-- The input words and output word of each AND gate, in circuit order. -/
def andTrace : List Gate → List (BitVec width) → List (List Nat × Nat)
  | [], _ => []
  | g :: gs, ws =>
    let value := gateWord ws g
    let next := andTrace gs (ws ++ [value])
    match g.op with
    | .and => (g.inputs.map (fun k => (ws.getD k 0).toNat), value.toNat) :: next
    | _ => next

private abbrev Pool (seeds used : Finset Nat) := seeds ∪ used

private def Generated (seeds used : Finset Nat) : Prop :=
  ∀ w ∈ used, ∃ a ∈ Pool seeds used, ∃ b ∈ Pool seeds used, a < w ∧ b < w ∧ a ||| b = w

private def Available (pool : Finset Nat) (ws : List (BitVec width)) : Prop :=
  ∀ w ∈ ws, w.toNat ∈ pool

private theorem read_available {pool : Finset Nat} {ws : List (BitVec width)}
    (zero : 0 ∈ pool) (ok : Available pool ws) (k : Nat) : (ws.getD k 0).toNat ∈ pool := by
  by_cases h : k < ws.length
  · rw [List.getD_eq_getElem _ _ h]
    exact ok _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact zero

private theorem or_operands {g : Gate} {ws : List (BitVec width)} {pool : Finset Nat}
    (op : g.op = .or) (arity : g.inputs.length ≤ 2) (zero : 0 ∈ pool)
    (ok : Available pool ws) :
    ∃ x ∈ pool, ∃ y ∈ pool, x ||| y = (gateWord ws g).toNat := by
  obtain ⟨_, ins⟩ := g
  subst_vars
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, ins⟩⟩⟩
  · exact ⟨0,zero,0,zero,by simp [gateWord]⟩
  · exact ⟨_,read_available zero ok a,0,zero,by simp [gateWord]⟩
  · exact ⟨_,read_available zero ok a,_,read_available zero ok b,by simp [gateWord]⟩
  · simp at arity

private theorem add_union {seeds used : Finset Nat} {v : Nat} (generated : Generated seeds used)
    (join : ∃ x ∈ Pool seeds used, ∃ y ∈ Pool seeds used, x ||| y = v) :
    ∃ next : Finset Nat, used ⊆ next ∧ next.card ≤ used.card + 1 ∧
      Generated seeds next ∧ v ∈ Pool seeds next := by
  by_cases old : v ∈ Pool seeds used
  · exact ⟨used,Subset.rfl,by omega,generated,old⟩
  let next := insert v used
  have inc : used ⊆ next := subset_insert _ _
  have grow : Pool seeds used ⊆ Pool seeds next := union_subset_union_right inc
  refine ⟨next,inc,card_insert_le ..,?_,mem_union_right _ (mem_insert_self ..)⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | prior
  · obtain ⟨x,hx,y,hy,eq⟩ := join
    have sx : x ≤ w := eq ▸ Nat.left_le_or
    have sy : y ≤ w := eq ▸ Nat.right_le_or
    exact ⟨x,grow hx,y,grow hy,lt_of_le_of_ne sx (fun e => old (e ▸ hx)),
      lt_of_le_of_ne sy (fun e => old (e ▸ hy)),eq⟩
  · obtain ⟨x,hx,y,hy,rest⟩ := generated w prior
    exact ⟨x,grow hx,y,grow hy,rest⟩

def isOr (g : Gate) : Bool := match g.op with | .or => true | _ => false

private theorem trace_budget (gs : List Gate) (ws : List (BitVec width)) (seeds used : Finset Nat)
    (mono : Monotone2 ⟨gs,0⟩) (zero : 0 ∈ seeds)
    (free : ∀ pair ∈ andTrace gs ws, pair.2 ∈ seeds)
    (initial : Available (Pool seeds used) ws) (built : Generated seeds used) :
    ∃ final : Finset Nat, used ⊆ final ∧ final.card ≤ used.card + gs.countP isOr ∧
      Generated seeds final ∧ Available (Pool seeds final) (wordRun gs ws) ∧
      ∀ pair ∈ andTrace gs ws, ∀ x ∈ pair.1, x ∈ Pool seeds final := by
  induction gs generalizing ws used with
  | nil => exact ⟨used,Subset.rfl,by simp,built,initial,by simp [andTrace]⟩
  | cons g gs ih =>
    have hg := mono g List.mem_cons_self
    have tail : Monotone2 ⟨gs,0⟩ := fun t ht => mono t (List.mem_cons_of_mem _ ht)
    let v := gateWord ws g
    let later := andTrace gs (ws ++ [v])
    have zeroIn : 0 ∈ Pool seeds used := mem_union_left _ zero
    have follow (next : Finset Nat) (inc : used ⊆ next) (gen : Generated seeds next)
        (member : v.toNat ∈ Pool seeds next) (freshFree : ∀ p ∈ later, p.2 ∈ seeds) :=
      ih (ws ++ [v]) next tail freshFree (by
        intro w hw
        rcases List.mem_append.mp hw with old | last
        · exact (union_subset_union_right inc) (initial _ old)
        · exact List.mem_singleton.mp last ▸ member) gen
    rcases (show g.op = .and ∨ g.op = .or by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hg.1) with hand | hor
    · have cuts : andTrace (g :: gs) ws =
          (g.inputs.map fun k => (ws.getD k 0).toNat, v.toNat) :: later := by simp [andTrace,hand,v,later]
      have member := free _ (cuts ▸ List.mem_cons_self)
      obtain ⟨final,inc,budget,gen,available,requests⟩ := follow used Subset.rfl built
        (mem_union_left _ member) (fun p hp => free p (cuts ▸ List.mem_cons_of_mem _ hp))
      refine ⟨final,inc,by simpa [List.countP_cons,isOr,hand] using budget,gen,available,?_⟩
      intro p hp x hx
      rw [cuts] at hp
      rcases List.mem_cons.mp hp with rfl | old
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
        exact (union_subset_union_right inc) (read_available zeroIn initial k)
      · exact requests _ old _ hx
    · have cuts : andTrace (g :: gs) ws = later := by simp [andTrace,hor,later,v]
      obtain ⟨next,inc,cost,gen,member⟩ := add_union built (or_operands hor hg.2 zeroIn initial)
      obtain ⟨final,inc',budget,done,available,requests⟩ := follow next inc gen member (cuts ▸ free)
      refine ⟨final,inc.trans inc',?_,done,available,cuts ▸ requests⟩
      simp only [List.countP_cons,isOr,hor,ite_true]
      omega

/-- The actual AND operands and the requested output pass the joint OR synthesis
test on every restriction to a finite set of Boolean samples. -/
theorem check_circuit_cut (C : Circuit) (mono : Monotone2 C) (roots : List (BitVec width)) :
    let cuts := andTrace C.gates roots
    let seeds := 0 :: roots.map BitVec.toNat ++ cuts.map Prod.snd
    let output := ((wordRun C.gates roots).getD C.output 0).toNat
    let requested := output :: cuts.flatMap Prod.fst
    let needed := (requested.filter fun w => !seeds.contains w).dedup
    let budget := C.gates.countP isOr
    search seeds budget (budget - needed.length) needed = true := by
  intro cuts seeds output requested needed budget
  apply (check_iff seeds requested budget).mpr
  have zero : 0 ∈ seeds.toFinset := by simp [seeds]
  have rootAvail : Available (Pool seeds.toFinset ∅) roots :=
    fun w hw => mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := BitVec.toNat) hw))))
  obtain ⟨used,_,bound,gen,all,req⟩ := trace_budget C.gates roots seeds.toFinset ∅ (fun g h => mono g h)
    zero (fun p hp => List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))))
    rootAvail (by simp [Generated])
  refine ⟨used,?_,by simpa only [Finset.card_empty,Nat.zero_add] using bound,gen⟩
  intro w hw
  obtain ⟨inside,outside⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
  have available : w ∈ Pool seeds.toFinset used := by
    rcases List.mem_cons.mp inside with rfl | hp
    · exact read_available (mem_union_left _ zero) all _
    · obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp hp
      exact req p hp w hx
  exact (mem_union.mp available).resolve_left (by simpa using outside)

#print axioms check_circuit_cut
end PEqualNP.CircuitOrBudget
