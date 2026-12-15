import DividerUpper
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def refill := lower ;; fill ;; upper ;; fill ;; CopyDivisor

def resting (e i b n : Nat) (rem : Bus) (g q xs : Bits) (r : Bank) :=
  finishRound e i rem g q xs (markers n [false]::Forge.binary b::[]::r)

theorem refillOk {d n : Nat} (e i b : Nat) (rem : Bus) (g q xs : Bits) (r : Bank)
    (h : n+1 ≤ d) (hb : (Forge.binary b).length ≤ d) :
    Good d refill (resting e i b n rem g q xs r)
      (startRound e i b n rem g q xs (markers n [false]::Forge.binary b::[]::r)) := by
  let m := markers n [false]
  let v := Forge.binary b
  let t := markers n [true,false]
  let z := valKey (e+1)
  let o := valKey (e+2)
  let u := Trial.pack rem.reverse []
  have a := lowerOk d g (valKey i) z o u [] [] q xs m v r
  have j := fillOk h g (valKey i) z o u [true,false] [true,false] q xs v r
  have k := upperOk d g (valKey i) z o u t t q xs m v r
  have f := fillOk h g (valKey i) z o u (false::t) (true::false::t) q xs v r
  have w := CopyDivisorOk g (valKey i) z o u (markers n (false::t))
    (markers n (true::false::t)) q xs m v r hb
  have res := a.next (j.next (k.next (f.next w)))
  have eqn : t = markers (n+1) [false] := markersSucc n [false]
  rw [markersSucc n (false::t),eqn] at res
  exact res
#print axioms refillOk
end SatReview.Gen.Hist.VM.Divider
