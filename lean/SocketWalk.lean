import SocketLog
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
structure Ready (a : Pins) (n d : Nat) : Prop where
  left : small d a.u
  right : small d a.v
  leftLen : a.u.length = n
  rightLen : a.v.length = n
  address : Trial.Ready d a.addr
  width : n ≤ a.addr.length
  keys : K (a.i+n) ≤ d
  bits : n ≤ d

def stateP (a : Pins) (j : Nat) (g m t c b y : Bits) (r : Bank) :=
  panel (tape (recordsP a j) g) (a.i+j) (Grove.stream (a.u.drop j) [])
      (Grove.stream (a.v.drop j) []) ++ (m::Trial.pack (planP a j).value []::[]::
        tail t c b y (Trial.pack (a.addr.drop j) []) r)

theorem runOnce {d n j : Nat} {a : Pins} (h : Ready a n d) (l : j < n)
    (g m t c b y : Bits) (r : Bank) :
    Forge.Walk d 7 putPort 1 (stateP a j g (true::m) t c b y r)
      (stateP a (j+1) g m t c b y r) := by
  have u := nextSignal a.u h.left j (by rw [h.leftLen]; exact l)
  have v := nextSignal a.v h.right j (by rw [h.rightLen]; exact l)
  have w := nextFrame a.addr j a.p.zero (Nat.lt_of_lt_of_le l h.width)
  have z := Nat.le_trans (kMono (Nat.add_le_add_left l a.i)) h.keys
  rw [stateP,stateP,u.left,v.left,w.left,newRecord,tapeJoin,newWire]
  exact putPortOk _ _ _ u.right v.right (h.address _ w.right) z
    (tape (recordsP a j) g) (Grove.stream (a.u.drop (j+1)) [])
    (Grove.stream (a.v.drop (j+1)) []) m (Trial.pack (planP a j).value []) t c b y
    (Trial.pack (a.addr.drop (j+1)) []) r

theorem walkP {d n : Nat} {a : Pins} (h : Ready a n d) (j : Nat) (l : j ≤ n)
    (g m t c b y : Bits) (r : Bank) :
    Forge.Walk d 7 putPort j (stateP a 0 g (markers j m) t c b y r)
      (stateP a j g m t c b y r) := by
  induction j generalizing m with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    rw [← markersSucc]
    exact (ih (Nat.le_of_succ_le l) (true::m)).append (runOnce h l g m t c b y r)
#print axioms runOnce
#print axioms walkP
end SatReview.Gen.Hist.VM.Socket
