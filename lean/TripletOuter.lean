import TripletMiddle
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def outerStep := LoadA ;; middle ;; wipe 8
def outer := each 11 outerStep
def scanA (k t : Nat) (cs : List Nat) : List Nat → Bool → Bool
  | [],f => f
  | a::as,f => scanA k t cs as (scanB k t a cs cs f)
def prefixB (f : Bool) (x : Bits) := [[],[f],[],[],[],[],[],x,[],[],[]]
def base (f : Bool) (x s m : Bits) (r : Bank) := prefixB f x ++ (s::m::r)
variable {d k t : Nat}
theorem outerWalk (as cs : List Nat) (r : Bank) (f : Bool)
    (l : k ≤ d) (p : t < 2^k) (q : (Character.codes k cs).length ≤ d) :
    let x := Direct.word k t
    let m := Character.codes k cs
    Forge.Walk d 11 outerStep as.length (base f x (Character.codes k as) m r)
      (base (scanA k t cs as f) x [false] m r) := by
  let x := Direct.word k t
  let m := Character.codes k cs
  induction as generalizing f with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons a as ih =>
    let w := Direct.word k a
    let s := Character.codes k as
    let v := scanB k t a cs cs f
    have h : w.length ≤ d := Nat.le_trans (Nat.le_of_eq (serializeLength k (asBit a))) l
    have a1 := LoadAOk [f] x w s m r h q
    have a2 := midOk a cs s r f l p q
    have a3 := clearAt [[],[v],[],[],[],[],[],x] w ([]::[]::s::m::r) h
    have e := once (prefixB f x) (frame w s) (m::r) (a1.next (a2.next a3))
    have g := e.append (ih v)
    rw [Nat.add_comm 1] at g
    exact g
def accepts (k t : Nat) (cs : List Nat) := scanA k t cs cs true
def code := Start.twin 12 11 ;; outer
theorem codeOk (cs : List Nat) (r : Bank)
    (l : k ≤ d) (p : t < 2^k) (q : (Character.codes k cs).length ≤ d) :
    let x := Direct.word k t
    let m := Character.codes k cs
    Good d Triplet.code (base true x [] m r) (base (accepts k t cs) x [] m r) := by
  let x := Direct.word k t
  let m := Character.codes k cs
  let z := [[true],[],[],[],[],[],x,[],[],[]]
  have u := twinOk (i:=11) (j:=10) (F:=fun U V => z++(V::U::r))
    ⟨fun V => ⟨z++[V],r,rfl,fun _ => rfl⟩,fun U => ⟨z,U::r,rfl,fun _ => rfl⟩⟩ m [] q
  exact u.next (Forge.Walk.exit (prefixB (accepts k t cs) x) [] (m::r)
    (outerWalk cs cs r true l p q) (Nat.le_trans (Character.count _ _) q))
#print axioms outerWalk
#print axioms codeOk
end SatReview.Gen.Hist.VM.Triplet
