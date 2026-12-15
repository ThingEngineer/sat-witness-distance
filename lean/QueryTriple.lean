import QueryLiteral
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat}
def send := connect (push 6 true) (connect emitLit (connect emitLit (connect emitLit (push 6 false))))
def sendTime (i : Nat) := 1+(2*i+1)+1+1+1
def rowTime (i j k : Nat) := 1+(sendTime i+(sendTime j+(sendTime k+1)))
def appendLit (l : Lit n) := litOut l.idx.val l.sign
def appendRow (l m p : Lit n) (y : Bits) :=
  false::appendLit p (appendLit m (appendLit l (true::y)))

theorem tripleRun (l m p : Lit n) (h k : Nat) (b y a : Bits) (r : Bank) :
    Runs send (raw (fields [l,m,p] a) h k b y r) (rowTime l.idx.val m.idx.val p.idx.val)
      (raw a h k b (appendRow l m p y) r) := by
  have e := pushRun [fields [l,m,p] a,tally h,tally k,b,[],[]] y ([]::r) true
  have u := Query.literalRun h k b r l.idx.val l.sign (fields [m,p] a) (true::y)
  have v := Query.literalRun h k b r m.idx.val m.sign (fields [p] a) (appendLit l (true::y))
  have w := Query.literalRun h k b r p.idx.val p.sign a (appendLit m (appendLit l (true::y)))
  have f := pushRun [a,tally h,tally k,b,[],[]] (appendLit p
    (appendLit m (appendLit l (true::y)))) ([]::r) false
  exact e.thenRun (u.thenRun (v.thenRun (w.thenRun f)))

theorem reverseRow (l m p : Lit n) (y t : Bits) :
    rev (appendRow l m p y) t = rev y (true::putList putLit [l,m,p] t) := by
  unfold appendRow appendLit
  rw [rev,litReverse,litReverse,litReverse]
  rfl
#print axioms tripleRun
#print axioms reverseRow
end SatReview.Gen.Hist.VM.Query
