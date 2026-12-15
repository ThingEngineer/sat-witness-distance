import EmitRestore
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def outputsCode := receiveAll ;; addAnchor ;; each 5 restoreKey ;; put 4 false
theorem outputsOk {d : Nat} (xs : Signals) (h : Small xs d) (n : xs.length ≤ d)
    (g : Bits) (r : Bank) :
    Good d outputsCode (ready (outputBits xs g) [] [] r)
      (ready g [false] (ownerBits (spares xs)) r) := by
  let o := ownerBits (spares xs)
  have a := receiveOk xs h n g r
  have b := anchorOk d (odd xs) g (pending xs [false]) r
  have k := restoreAll xs h g [false] (padding (odd xs)) r
  have u := Forge.Walk.exit [g,[],[],[],[]] [] ([]::[]::[]::[]::[]::o::[]::[]::r) k n
  have v := write d [g,[],[],[]] [] ([]::[]::[]::[]::[]::[]::o::[]::[]::r) false
  exact a.next (b.next (u.next v))

def encode (gs : Gates) (xs : Signals) := outputBits xs (tape gs [false])
def mainCode := outputsCode ;; gateLoop
def start (b : Bits) (r : Bank) := ready b [] [] r
def finalBank (gs : Gates) (xs : Signals) (r : Bank) :=
  bare (Forge.signs (expand gs)) (ownerBits (Gen.slots (expand gs) (spares xs))) r

theorem emitOk (gs : Gates) (xs : Signals) (r : Bank) :
    Good (encode gs xs).length mainCode (start (encode gs xs) r) (finalBank gs xs r) := by
  have h := outputBounds xs (tape gs [false])
  exact (outputsOk xs h.right.right h.left (tape gs [false]) r).next
    (gateOk gs h.right.left (spares xs) r)
#print axioms outputsOk
#print axioms emitOk
end SatReview.Gen.Hist.VM.Emit
