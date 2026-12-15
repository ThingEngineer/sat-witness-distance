import ReviseArithmetic
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def move := Forge.fork 0 (fun b => put 4 b ;; put 5 true)
def bank (x : Bits) (w : Nat) (y : Bits) (k : Nat) (r : Bank) :=
  x::[]::[]::Roster.ticks w::y::Roster.ticks k::r
theorem forward (d : Nat) (a b y : Bits) (k : Nat) (r : Bank) :
    Forge.Walk d 3 move a.length (bank (a++b) a.length y k r)
      (bank b 0 (rev a y) (a.length+k) r) := by
  induction a generalizing y k with
  | nil => rw [List.length_nil,Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
  | cons x a ih =>
    let w := Roster.ticks a.length
    let t := Roster.ticks k
    let u := a++b
    have h := (Forge.write d [u,[],[],w] y (t::r) x).next
      (Forge.write d [u,[],[],w,x::y] t r true)
    have f := chooseBit [] u ([]::[]::w::y::t::r) x (fun v => put 4 v ;; put 5 true) h
    have j := once [x::u,[],[]] w (y::t::r) f
    have g := j.append (ih (x::y) (k+1))
    rw [Nat.add_comm 1] at g
    rw [List.length_cons,Nat.succ_add]
    exact g
#print axioms forward
end SatReview.Gen.Hist.VM.Revise
