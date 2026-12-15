import DividerSpec
namespace SatReview.Gen.Hist.VM.Divider
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem maintained {d e n : Nat} (i b : Nat) (rev : Bus) (j : Nat) (qr : Bus × Bus)
    (l : qr.snd.length = n+1) (k : n+1 ≤ d) (he : K (e+2) ≤ d)
    (hr : Trial.Ready d qr.snd) (hx : Trial.Fits d (rev.getD j (consts e).zero))
    (hi : K (i + 8*(n+1)) ≤ d) :
    let u := divStep (consts e) (n+1) b rev j qr i
    u.next = i + 8*(n+1) ∧ u.value.snd.length = n+1 ∧
      Trial.Ready d u.value.snd ∧ Trial.Fits d (u.value.fst.getD 0 (consts e).zero) := by
  let x := rev.getD j (consts e).zero
  let a := shiftJob e i b n x qr.snd
  have hw : a.w = n+1 := shiftWidth e i b x qr.snd l
  have bound : K (a.i + 8*a.w) ≤ d := by rw [hw]; exact hi
  have room : a.Room d :=
    ⟨he,Nat.le_trans (kMono (Nat.add_le_add_left
      (Nat.mul_le_mul_right a.w (by decide : 5 ≤ 8)) a.i)) bound,
      readyCons hx (cutReady hr l),Nat.le_trans (Nat.le_of_eq hw) k⟩
  have lock := a.pickRoom room bound
  have res := lock.result (Nat.le_refl _)
  have u := projections a hw
  have first : (muxAt a (n+1)).next = i + 8*(n+1) := by
    rw [← u.left,Pick.indexEq,Job.endKey,hw]
    rfl
  have len : (muxAt a (n+1)).value.length = n+1 := by
    rw [← u.right.left,Pick.wordEq,← hw,← a.pickWidth]
    exact (revLength _ []).trans res.right
  have hr' : Trial.Ready d (muxAt a (n+1)).value := by
    rw [← u.right.left,Pick.wordEq]
    exact readyRev res.left
  have ctrl : Trial.Fits d (sumAt a (n+1)).value.snd := by
    rw [← u.right.right.left]
    exact lock.control
  exact ⟨first,len,hr',ctrl⟩
#print axioms maintained
end SatReview.Gen.Hist.VM.Divider
