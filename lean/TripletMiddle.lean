import TripletLoadA
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def midStep := LoadB ;; inner ;; wipe 9
def middle := each 10 midStep
def scanB (k t a : Nat) (cs : List Nat) : List Nat → Bool → Bool
  | [],f => f
  | b::bs,f => scanB k t a cs bs (scanC k t a b cs f)
def panel (f : Bool) (x a : Bits) := [[],[f],[],[],[],[],[],x,a,[]]
def board (f : Bool) (x a s : Bits) (r : Bank) := panel f x a ++ (s::r)
variable {d k t : Nat}
theorem midWalk (a : Nat) (bs cs : List Nat) (u : Bits) (r : Bank) (f : Bool)
    (l : k ≤ d) (p : t < 2^k) (q : (Character.codes k cs).length ≤ d) :
    let x := Direct.word k t
    let y := Direct.word k a
    let z := u::Character.codes k cs::r
    Forge.Walk d 10 midStep bs.length
      (board f x y (Character.codes k bs) z)
      (board (scanB k t a cs bs f) x y [false] z) := by
  let x := Direct.word k t
  let y := Direct.word k a
  let m := Character.codes k cs
  let z := u::m::r
  induction bs generalizing f with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons b bs ih =>
    let w := Direct.word k b
    let s := Character.codes k bs
    let v := scanC k t a b cs f
    have h : w.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit b))) l
    have a1 := LoadBOk [f] x y u w s m r h q
    have a2 := innerOk a b f cs (s::z) l p (Nat.le_trans (Character.count _ _) q)
    have a3 := clearAt [[],[v],[],[],[],[],[],x,y] w (s::z) h
    have e := once (panel f x y) (frame w s) z (a1.next (a2.next a3))
    have g := e.append (ih v)
    rw [Nat.add_comm 1] at g
    exact g
theorem midOk (a : Nat) (cs : List Nat) (u : Bits) (r : Bank) (f : Bool)
    (l : k ≤ d) (p : t < 2^k) (q : (Character.codes k cs).length ≤ d) :
    let x := Direct.word k t
    let y := Direct.word k a
    let m := Character.codes k cs
    Good d middle (board f x y m (u::m::r))
      (board (scanB k t a cs cs f) x y [] (u::m::r)) :=
  Forge.Walk.exit (panel (scanB k t a cs cs f) (Direct.word k t) (Direct.word k a)) []
    (u::Character.codes k cs::r) (midWalk a cs cs u r f l p q)
    (Nat.le_trans (Character.count _ _) q)
#print axioms midWalk
#print axioms midOk
end SatReview.Gen.Hist.VM.Triplet
