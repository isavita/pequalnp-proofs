import ExactSymbols
import ExactHeaders
import ExactDrops
import ExactDescriptors
import ExactPayload
import ExactPrices
import InversionLower

namespace SixInput128114.Certificates
open SynthesisBounds TableRestriction PaidCircuit

def rule (i : Nat) := priceOf pricesGrid i
def entry (i : Nat) := wordAt descriptorsGrid i
def voucher (i : Nat) := ticket (descriptor rule (entry i))
def entryTest (i : Nat) := checkEntry target 498 rule (entry i)
def gateState (i : Nat) := state (wordAt symbolsGrid) 10 (wordAt headersGrid i)
def tagsAt (i : Nat) := unpack 17 2500 (wordAt payloadGrid i)
def job (i : Nat) := nodeTest target 23112 gateState (wordAt dropsGrid) voucher tagsAt i

end SixInput128114.Certificates
