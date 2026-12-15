import EmitDecode
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem dispatchOk {d : Nat} (a : Gate) (h : Fits (args a) d) :
    Issues d dispatch (args a) (gateBits a) (rows a) := by
  cases a with
  | alloc x => exact left selectPin (lineOk _ h (declareLine .a))
  | pin x => exact right (lineCode (declareLine .a)) (left selectRaw (renderOk _ h pins))
  | raw x y z =>
    exact right (lineCode (declareLine .a)) (right (render pins)
      (left selectLink (lineOk _ h literalRow)))
  | bridge x y =>
    exact right (lineCode (declareLine .a)) (right (render pins)
      (right (lineCode literalRow) (left selectLogic (renderOk _ h bridgeLines))))
  | logic op x y i =>
    exact right (lineCode (declareLine .a)) (right (render pins)
      (right (lineCode literalRow) (right (render bridgeLines) (left selectMaj (logicOk op x y i h)))))
  | maj x y z i t =>
    exact right (lineCode (declareLine .a)) (right (render pins)
      (right (lineCode literalRow) (right (render bridgeLines)
        (right logicCode (majorityOk x y z i t h)))))

def stepCode := readFields ;; dispatch ;; eraseFields
def recordBits (a : Gate) (g : Bits) := fields (args a) (gateBits a g)
def suffixBank (g : Bits) (ts : Rows) (tail : Bus) (r : Bank) :=
  ready g (Forge.signs ts) (ownerBits (Gen.slots ts tail)) r

theorem stepOk {d : Nat} (a : Gate) (h : Fits (args a) d)
    (g : Bits) (ts : Rows) (tail : Bus) (r : Bank) :
    Good d stepCode (suffixBank (recordBits a g) ts tail r)
      (suffixBank g (rows a++ts) tail r) := by
  have u := readOk _ h (gateBits a g) (Forge.signs ts) (ownerBits (Gen.slots ts tail)) r
  have t := dispatchOk a h g ts tail r
  have w := eraseOk _ h g (Forge.signs (rows a++ts)) (ownerBits (Gen.slots (rows a++ts) tail)) r
  exact u.next (t.next w)
#print axioms dispatchOk
#print axioms stepOk
end SatReview.Gen.Hist.VM.Emit
