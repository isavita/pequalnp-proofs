import LayerJoin

namespace TableRestriction
open SynthesisBounds

def startAt (s : List Nat) : Position := (s,0,0,0,0)

lemma certifiedStarts {Z tab mask budget : Nat} {flip : Bool} {pts : List Nat}
    {states : List (List Nat)}
    (hbase : baseOK true flip Z tab mask pts [] [] = true)
    (hstarts : (chkSubsCollect true Z (normZ true Z tab) mask pts [] [] budget
      (varsSorted true Z) [] (initialJobs budget states)).isSome = true)
    (verified : verifiedNodes Z tab budget (states.map startAt)) :
    LowU true Z tab (budget+1) := by
  apply prove_lowU_jobs true flip Z tab mask pts [] [] budget _ hbase True.intro hstarts
  intro j hj
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
  have done := verified_at verified (List.mem_map.mpr ⟨s,hs,rfl⟩ : startAt s ∈ states.map startAt)
  exact fun path hlen hp _ => done path hlen hp

end TableRestriction
