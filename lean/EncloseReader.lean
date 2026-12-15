import LaunchExact
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def readCode (i j : Nat) (tag : Bool) : Listing :=
  let e := if tag then 4 else 5
  [.take i 5 e 1,.take i 2 2 3,.put j false 0,.put j true 0,
    .put j true 5]
def tagged (tag : Bool) (b : Bits) := if tag then true::b else b
variable {i j : Nat} {F : Bits → Bits → Bank}
theorem walk (g : PairAt i j F) (tag : Bool) (a b t : Bits) :
    let P := readCode i j tag
    Route P ⟨0,F (frame a t) b⟩ (3*a.length+2)
      ⟨P.length,F t (tagged tag (rev a b))⟩ := by
  let P := readCode i j tag
  let e := if tag then 4 else 5
  have step (x z : Bits) (v : Bool) :
      Route P ⟨0,F (v::x) z⟩ 1 ⟨if v then 1 else e,F x z⟩ := by
    cases v <;> exact popPort (show At P 0 (.take i 5 e 1) from rfl) (g.left z) (_::x)
  induction a generalizing b with
  | nil =>
    have f := step t b false
    cases tag with
    | false => exact f.weaken (by decide)
    | true => exact f.join (putPort (show At (readCode i j true) 4 (.put j true 5) from rfl)
        (g.right t) b)
  | cons v a ih =>
    have k := step (v::frame a t) b true
    have u := popPort (show At P 1 (.take i 2 2 3) from rfl) (g.left b) (v::frame a t)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*a.length),Nat.add_assoc]
    cases v with
    | false =>
      exact ((k.join u).join (putPort (show At P 2 (.put j false 0) from rfl)
        (g.right (frame a t)) b)).join (ih (false::b))
    | true =>
      exact ((k.join u).join (putPort (show At P 3 (.put j true 0) from rfl)
        (g.right (frame a t)) b)).join (ih (true::b))
#print axioms walk
end SatReview.Gen.Hist.VM.Enclose
