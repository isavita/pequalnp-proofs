import GridRuntime
namespace PEqualNP.Outside.V_meta_124687__k15.Runtime
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)


def initialStates (words : List W) (comparisons guard allowance k : ℕ) : List St :=
  ((enumerateSublists words).filter (okRoot comparisons guard allowance k)).map
    (fun root => ⟨0, allowance - sumC root, root⟩)


private lemma ok_correct (m g c k : ℕ) (ws : List W) :
    okRoot m g c k ws = PEqualNP.Outside.V_meta_124687__k15.okRoot m g c k ws := by
  simp only [okRoot, PEqualNP.Outside.V_meta_124687__k15.okRoot, disj_correct]
theorem initial_correct (words : List W) (m g c k : ℕ) :
    initialStates words m g c k = PEqualNP.Outside.V_meta_124687__k15.initialStates words m g c k := by
  unfold initialStates PEqualNP.Outside.V_meta_124687__k15.initialStates
  rw [show okRoot m g c k = PEqualNP.Outside.V_meta_124687__k15.okRoot m g c k from funext (ok_correct m g c k)]
end PEqualNP.Outside.V_meta_124687__k15.Runtime
#print axioms PEqualNP.Outside.V_meta_124687__k15.Runtime.initial_correct
