import FastCoverage
import PEqualNP.Library.MonotoneSignalClosure

namespace MonotoneMatrix5577210073.FastGiven
open PEqualNP.MonotoneSignalClosure
open PEqualNP.Outside.V_meta_124220__k18_search
open Group4.Fanout Target ProducerOrder

private theorem as_reach {h : List Nat} {v : Nat} (hv : Closure h v) : Reach h v := by
  induction hv with
  | zero => exact .zero
  | prev mem => exact .prev mem
  | join _ _ a b => exact .join a b
  | meet _ _ a b => exact .meet a b

private theorem stages_append {a b : List (Nat × Nat)} {x y z : List Nat}
    (h : Stages a x y) (k : Stages b y z) : Stages (a ++ b) x z := by
  induction a generalizing x with
  | nil => exact h ▸ k
  | cons p ps ih =>
    obtain ⟨u,v,hu,hv,rest⟩ := h
    exact ⟨u,v,hu,hv,ih rest⟩

private theorem generated_stages {ps : List (Nat × Nat)} {ws : List Nat}
    (g : Generated ps ws) : Stages ps.reverse [] ws := by
  induction g with
  | nil => rfl
  | @gate old h a b u v _ hu hv ih =>
    rw [List.reverse_cons]
    apply stages_append ih
    exact ⟨u,v,as_reach hu,as_reach hv,rfl⟩

/-- Every candidate family arising from an actual 17-gate circuit passes
the order and monotone-closure test on its 36 promised inputs. -/
theorem necessary_family {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
    (K : Realization S) (fam : List (Nat × Nat)) (per : (ProducerWire.chronological K).Perm fam) :
    someOrder 36 5577210073 fam [] = true := by
  apply (someOrder_iff (by decide) _ _).mpr
  refine ⟨_,_,per,?_,as_reach (ProducerWire.final_in_closure K)⟩
  simpa using generated_stages (ProducerWire.generated K)

#print axioms necessary_family
end MonotoneMatrix5577210073.FastGiven
