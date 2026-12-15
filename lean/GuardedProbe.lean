import GuardedClear
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def checkCode := strip ;; sense
def probe : Piece := ⟨checkCode.code,Forge.price checkCode⟩
def finish := Flow.join Guarded.read (Flow.join probe Clear)
def marked (b : Bool) (y t : Bits) (r : Bank) :=
  [b]::y::t::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem probeOk (y t x : Bits) (n : Nat) (r : Bank) :
    Executes probe (Guarded.slot y t x (rest n r))
      ([decide (n < x.length)]::y::t::(x.drop n).drop 1::[]::[]::[]::[]::r) := by
  let a := Guarded.slot y t x (rest n r)
  let d := Flow.mass a
  have l := Character.marks (k:=n) (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have u := Forge.Walk.exit [[],y,t,x.drop n,[],[],[]] [] r (stripOk d n y t x r) l
  rw [← Guarded.live]
  exact Flow.charge (u.next (senseOk d y t _ _))
theorem finishOk (y : Bits) (v : HistoryState) (w : Nat) (r : Bank) :
    Executes Guarded.finish (Quotas.mid ⟨[],y,historyBits v,[]⟩ w r)
      (marked (test w v.snd) y (historyBits v) r) := by
  let x := Forge.binary v.snd
  let t := historyBits v
  let u := Roster.ticks w
  have a := readOk y x (Revise.maps v) u (Schedule.inputs y r)
  have b := probeOk y t x (w+1) (Schedule.inputs y r)
  exact Flow.link a (Flow.link b (ClearOk [test w v.snd] y t ((x.drop (w+1)).drop 1)
    (tally (Schedule.span y)) (tally (Schedule.width y)) (tally (counts y).fst) r))
#print axioms probeOk
#print axioms finishOk
end SatReview.Gen.Hist.VM.Guarded
