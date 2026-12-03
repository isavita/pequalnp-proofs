import CoverCheck
namespace TableRestriction
open SynthesisBounds

def verifiedNodes (Z tab k : Nat) : List Position → Prop
  | [] => True
  | p::ps => excluded Z tab k p ∧ verifiedNodes Z tab k ps

lemma verified_at {Z tab k : Nat} {ps : List Position} (v : verifiedNodes Z tab k ps)
    {p : Position} (h : p ∈ ps) : excluded Z tab k p := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with eq | mem
    · subst p; exact v.1
    · exact ih v.2 mem

lemma join_named {Z tab k mask : Nat} {flip : Bool} {pts : List Nat} {p : Position} {ps : List Position}
    (hz : Z ≤ full64) (hm : ptsMaskOK true flip Z tab mask pts = true)
    (hn : p.1 ≠ [normZ true Z tab]) (hs : nextPositions Z mask pts k p = ps)
    (hv : verifiedNodes Z tab k ps) : excluded Z tab (k+1) p := by
  rcases p with ⟨s,o,a,b,d⟩
  apply split_position hz hm hn
  intro q hq
  exact verified_at hv (hs ▸ hq)

lemma verified_by_tree {Z tab k mask : Nat} {flip : Bool} {pts : List Nat}
    {records : List (Nat × Nat)} (hz : Z ≤ full64) (hm : ptsMaskOK true flip Z tab mask pts = true)
    (available : ∀ r ∈ records, LowU true r.1 tab r.2) (ps : List Position) (trees : List Certificate)
    (h : pairCheck (checkTree Z tab mask pts records k) ps trees = true) :
    verifiedNodes Z tab k ps := by
  induction ps generalizing trees with
  | nil => trivial
  | cons p ps ih =>
    cases trees with
    | nil => simp [pairCheck] at h
    | cons t ts =>
      simp only [pairCheck,Bool.and_eq_true] at h
      exact ⟨checkTree_sound hz hm available _ _ _ h.1, ih _ h.2⟩

lemma verified_append {Z tab k} {ps qs : List Position} (h : verifiedNodes Z tab k ps)
    (h' : verifiedNodes Z tab k qs) : verifiedNodes Z tab k (ps ++ qs) := by
  induction ps with
  | nil => exact h'
  | cons p ps ih => exact ⟨h.1,ih h.2⟩

end TableRestriction
