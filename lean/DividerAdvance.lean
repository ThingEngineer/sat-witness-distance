import DividerRefill
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def stateD (a : Plan) (j : Nat) (g : Bits) :=
  resting a.e (part a j).next a.b a.n (part a j).value.snd (tape (recordD a j) g)
    (Trial.pack (part a j).value.fst []) (Trial.pack ((inputD a).drop j) []) []

def cycleD := refill ;; roundCode

theorem restAppend (e i b n : Nat) (rem : Bus) (g q xs : Bits) (r : Bank) :
    resting e i b n rem g q xs [] ++ r = resting e i b n rem g q xs r := rfl

theorem cycleOk {a : Plan} {d j : Nat} (h : Suitable a d) (l : j < widthD a)
    (g : Bits) (r : Bank) :
    Good d cycleD (stateD a j g ++ r) (stateD a (j+1) g ++ r) := by
  have u := stable h j (Nat.le_of_lt l)
  have hi := h.bound l
  rw [← u.fresh] at hi
  have jl : j < (inputD a).length := by rw [h.busSize]; exact l
  have f := nextFrame (inputD a) j (consts a.e).zero jl
  let t := tape (recordD a j) g
  let x := Trial.pack ((inputD a).drop (j+1)) []
  let y := packetWord (digitsOf ((inputD a).getD j (consts a.e).zero)) x
  have p := refillOk (n:=a.n) a.e (part a j).next a.b (part a j).value.snd
    t (Trial.pack (part a j).value.fst []) y r h.width h.digits
  have b := roundExact (n:=a.n) (part a j).next a.b (inputD a) j (part a j).value
    u.length h.width h.constants u.remainder (h.atBit l) h.digits hi t x
    (markers a.n [false]::Forge.binary a.b::[]::r)
  rw [stateD,stateD,restAppend,restAppend,f.left,oneMore,tapeJoin]
  exact p.next b
#print axioms restAppend
#print axioms cycleOk
end SatReview.Gen.Hist.VM.Divider
