import TrialProjection
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def roundCode := prepare ;; arithmetic true ;; QuotientBit

theorem roundExact {d n e : Nat} (i b : Nat) (rev : Bus) (j : Nat) (qr : Bus × Bus)
    (l : qr.snd.length = n+1) (k : n+1 ≤ d) (he : K (e+2) ≤ d)
    (hr : Ready d qr.snd) (hx : Fits d (rev.getD j (consts e).zero))
    (hb : (Forge.binary b).length ≤ d) (hi : K (i + 8*(n+1)) ≤ d)
    (g xs : Bits) (r : Bank) :
    let u := divStep (consts e) (n+1) b rev j qr i
    Good d roundCode (startRound e i b n qr.snd g (pack qr.fst [])
      (packetWord (digitsOf (rev.getD j (consts e).zero)) xs) r)
      (finishRound e u.next u.value.snd
        (tape (divLog (consts e) (n+1) b rev j qr i).gates g)
        (pack u.value.fst []) xs r) := by
  let x := rev.getD j (consts e).zero
  let a := shiftJob e i b n x qr.snd
  have hw : a.w = n+1 := shiftWidth e i b x qr.snd l
  have bound : K (a.i + 8*a.w) ≤ d := by rw [hw]; exact hi
  have room : a.Room d :=
    ⟨he,Nat.le_trans (kMono (Nat.add_le_add_left
      (Nat.mul_le_mul_right a.w (by decide : 5 ≤ 8)) a.i)) bound,
      readyCons hx (cutReady hr l),Nat.le_trans (Nat.le_of_eq hw) k⟩
  have p := prepareOk i b x qr.snd l (Nat.le_of_succ_le k) he hr hx g (pack qr.fst []) xs r
  have t := a.commit room bound hb g (pack qr.fst []) xs r
  have u := projections a hw
  rw [u.left,u.right.left,u.right.right.left,u.right.right.right] at t
  exact p.next t
#print axioms roundExact
end SatReview.Gen.Hist.VM.Trial
