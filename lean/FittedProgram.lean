import FittedCall
namespace SatReview.Gen.Hist.VM.Fitted
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {α : Exponent} {n : Nat} (P : Plan α) (g : CNF n)
def input (v : HistoryState) (r : Bank) :=
  Broad.entry (stage P g v) (source P g) P.b (height P g) (putCNF g []::r)
def endBank (v : HistoryState) (r : Bank) :=
  let d := stage P g v
  waiting (compact d) [] (Broad.tail d (putCNF g []::r))
def build := Broad.generator (Height.side P.b) (toll P)
def code := Broad.machine (Height.side P.b) (toll P)
def charge := (Broad.priceOf (Height.side P.b) (toll P)).clock
def program := Broad.device (Height.side P.b) (toll P)
variable {a : Answers} {v : HistoryState}
theorem streams (w : Width g) (h : reached P g a v) (ask : threshold (base P g) ≤ v.snd)
    (r : Bank) :
    Executes (build P) (input P g v r)
      (Forward.output (stage P g v) (Broad.saved (putCNF g []::r))) := by
  have k := stageLegal P g w h
  have q := Height.valid P.b g (Nat.lt_of_lt_of_le (by decide) P.large) v k
  exact Broad.generated _ _ _ _ _ _ _ k q (reachLayout (layout P g) h)
    rfl (rankSize P g v) P.rows (keys P g w h ask (frameFits _ _).left)
theorem joinRows {p : Piece} {x : Bank} (d : Input) (r : Bank)
    (j : Executes p x (Forward.output d (Broad.saved r))) :
    Runs (connect p.code streamReady) (arena x)
      ((Flow.joinFee p.clock streamSetup).clock.bound (Flow.mass x))
      (waiting (compact d) [] (Broad.tail d r)) := by
  have z := streamReadyOk d (Forward.data d::ownerBits (owners d)::Broad.saved r)
  exact Broad.finish (waiting (compact d) [] (Broad.tail d r)) j z
theorem machine (w : Width g) (h : reached P g a v) (ask : threshold (base P g) ≤ v.snd)
    (r : Bank) :
    Runs (code P) (arena (input P g v r))
      ((charge P).bound (Flow.mass (input P g v r))) (endBank P g v r) := by
  exact joinRows (stage P g v) (putCNF g []::r) (streams P g w h ask r)
theorem exactQuery (w : Width g) (h : reached P g a v) (ask : threshold (base P g) ≤ v.snd)
    (r : Bank) (coins : Bits) :
    run (program P) (VM.pack (arena (input P g v r))) coins =
      (true,VM.pack (endBank P g v r)) :=
  timedDeviceRun (machine P g w h ask r) (charge P) (Nat.le_refl _) coins
#print axioms streams
#print axioms joinRows
#print axioms machine
#print axioms exactQuery
end SatReview.Gen.Hist.VM.Fitted
