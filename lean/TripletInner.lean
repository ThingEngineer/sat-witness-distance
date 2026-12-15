import TripletCopy
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def visit := Copy ;; check
def inner := each 6 visit
def row (k t a b : Nat) (f : Bool) (cs : List Nat) (r : Bank) :=
  slot f [] [] [] (Character.codes k cs) (Direct.word k t::Direct.word k a::Direct.word k b::r)
def scanC (k t a b : Nat) : List Nat → Bool → Bool
  | [],f => f
  | c::cs,f => scanC k t a b cs (flag f t (Triplet.sum k a b c))
theorem along {d k t : Nat} (a b : Nat) (f : Bool) (cs : List Nat) (r : Bank)
    (l : k ≤ d) (p : t < 2^k) :
    Forge.Walk d 6 visit cs.length (Triplet.row k t a b f cs r)
      (Triplet.row k t a b (scanC k t a b cs f) [] r) := by
  induction cs generalizing f with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons c cs ih =>
    let s := Character.codes k cs
    let w := frame (Direct.word k c) s
    let u := Direct.word k t::Direct.word k a::Direct.word k b::r
    have m (n : Nat) : (Direct.word k n).length ≤ d :=
      Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit n))) l
    have y := CopyOk [f] w _ _ _ r (m t) (m a) (m b)
    have x := once [[],[f],[],[],[],[]] w u (y.next (checkOk a b c f s u l p))
    have z := x.append (ih _)
    rw [Nat.add_comm 1] at z
    exact z
theorem innerOk {d k t : Nat} (a b : Nat) (f : Bool) (cs : List Nat) (r : Bank)
    (l : k ≤ d) (p : t < 2^k) (q : cs.length ≤ d) :
    Good d inner (Triplet.row k t a b f cs r)
      (slot (scanC k t a b cs f) [] [] [] []
        (Direct.word k t::Direct.word k a::Direct.word k b::r)) :=
  Forge.Walk.exit [[],[scanC k t a b cs f],[],[],[],[]] []
    (Direct.word k t::Direct.word k a::Direct.word k b::r) (along a b f cs r l p) q
#print axioms along
#print axioms innerOk
end SatReview.Gen.Hist.VM.Triplet
