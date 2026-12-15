import QueryMeasure
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Register 8 holds the measured packet length, 9 the original variable count.
-- Values saved on 7 have a delimiter above the reversed packet.
inductive Expr where
  | value (a : Nat)
  | size
  | vars
  | times (a b : Expr)

def evalAt (s n : Nat) : Expr → Nat
  | .value a => a
  | .size => s+1
  | .vars => n
  | .times a b => evalAt s n a * evalAt s n b

def program : Expr → Listing
  | .value a => literal a
  | .size => connect (Schedule.read 0) inc
  | .vars => Schedule.read 1
  | .times a b => timesCode (program a) (program b)

def effort (s n : Nat) : Expr → Nat
  | .value a => (twiceTime a+1)*(digits a a).length
  | .size => Schedule.readTime s + 1
  | .vars => Schedule.readTime n
  | .times a b =>
    let i := evalAt s n a
    let j := evalAt s n b
    (effort s n a + Schedule.saveTime i + effort s n b) + productTime i j

def arith (h : Head) (s n a : Nat) (z : Bits) (r : Bank) :=
  mem h a 0 z (tally s::tally n::r)

theorem compute (e : Expr) (h : Head) (s n : Nat) (z : Bits) (r : Bank) :
    Runs (program e) (arith h s n 0 z r) (effort s n e) (arith h s n (evalAt s n e) z r) := by
  induction e generalizing z with
  | value a => exact Schedule.literalRun h z _ a
  | size => exact (readRun h z [] (tally n::r) s).thenRun (incRun h z _ s)
  | vars => exact readRun h z [tally s] r n
  | times a b ha hb =>
    have u := (ha z).thenRun (saveCountRun h _ z _)
    have v := u.thenRun (hb (Schedule.counter (evalAt s n a) z))
    exact v.thenRun (productRun h z _ _ _)
#print axioms compute
end SatReview.Gen.Hist.VM.Query
