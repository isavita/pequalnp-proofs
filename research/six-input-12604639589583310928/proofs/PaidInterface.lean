import PaidConclusion

namespace PaidCircuit
open SynthesisBounds TableRestriction

def prepare (prices : List (Nat × Nat)) (codes : Blocks Nat) : Blocks Ticket :=
  codes.map (List.map fun i => ticket (codesDescriptor prices i))

def entryOK (t : Nat) (prices : List (Nat × Nat)) (i : Nat) : Bool :=
  decide (i % 1024 < prices.length) && basicTicket full64 t (codesDescriptor prices i)

lemma ready_prices {prices : List (Nat × Nat)} {codes : Blocks Nat} {t : Nat}
    (floors : verifiedPrices t prices) (ok : codes.all (fun bs => bs.all (entryOK t prices)) = true) :
    ∀ b ∈ prepare prices codes, ∀ v ∈ b, ValidTicket full64 t v := by
  intro b hb v hv
  obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok bs hbs) i hi
  simp only [entryOK,Bool.and_eq_true,decide_eq_true_eq] at h
  apply ticket_valid h.2
  have m : prices.getD (i%1024) (0,0) ∈ prices := by
    simp only [List.getD,List.getElem?_eq_getElem h.1,Option.getD_some,List.getElem_mem]
  exact price_member floors _ m

def decodeTape (g : Codebook) (code : Nat) : List Nat :=
  decoded g.1 g.2.1 g.2.2.2 (unpack g.2.2.1 20000 code)

def tapeAt (g : Codebook) (bl : Blocks Nat) (i : Nat) : List Nat :=
  decodeTape g ((lookupBlock bl i).getD 1)

end PaidCircuit
