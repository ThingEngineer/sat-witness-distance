import SeriesSize
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def job (d : Input) : Series.JobH :=
  ⟨d.extra,lengthID d.extra,d.extra+2,d.r,extended d.extra,d.maps⟩

theorem positive (e : Nat) (x : Wire) (hx : x ∈ extended e) : x.pos = true := by
  cases Divider.memberRead (extended e) x (plain (e+1)) hx with
  | intro j h =>
    have k : rankWire e j = x := h
    rw [← k,← rankPositive e j]
    rfl

theorem before (d : Input) :
    Divider.Framed (Flow.plan (Series.item (job d) 0)) (prefixTape d) := by
  let e := d.extra
  have t := prefixCount e d.limit
  have z : lengthID e ≤ (initialPart e d.limit).length := by
    rw [t.right.right,t.left]
    exact Nat.add_le_add_left (by decide : 18 ≤ 20) _
  have p := Nat.le_trans z (Nat.le_trans (Nat.le_add_right _ _) (tapeLower _ [false]))
  have b : e+2 ≤ lengthID e := Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
  exact ⟨extendedSize e,positive e,b,p⟩

theorem tables {ms : List MapData} {r now old : Nat} (h : Chain r ms now old) (k : Nat) :
    (ms.getD k ⟨0,[]⟩).kept.length ≤ 2^r := by
  induction h generalizing k with
  | start => cases k <;> exact Nat.zero_le _
  | push u _ ih =>
    cases k with
    | zero => exact u.left.size
    | succ k => exact ih k
#print axioms positive
#print axioms before
#print axioms tables
end SatReview.Gen.Hist.VM.Replay
