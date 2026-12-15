import CandidateClean
namespace SatReview.Gen.Hist.VM.Candidate
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def send (v : Bool) := put 2 v ;; put 2 true
def step := Forge.fork 1 send
def desk (x t : Bits) (n : Nat) (r : Bank) :=
  []::x::frame t []::Roster.ticks n::r
theorem one (d : Nat) (x t : Bits) (n : Nat) (r : Bank) :
    Forge.Walk d 3 step 1 (desk x t (n+1) r)
      (desk (x.drop 1) (digit (Selector.val x) 0::t) n r) := by
  let u := frame t []
  let s := Roster.ticks n
  have g (a : Bits) (b : Bool) : Good d (send b) ([]::a::u::s::r)
      (desk a (b::t) n r) :=
    (Forge.write d [[],a] u (s::r) b).next (Forge.write d [[],a] (b::u) (s::r) true)
  cases x with
  | nil => exact once [[],[],u] s r (Start.chooseEmpty [[]] (u::s::r) send (g [] false))
  | cons b x =>
    rw [valCons,Direct.lowBit]
    exact once [[],b::x,u] s r (chooseBit [[]] x (u::s::r) b send (g x b))
theorem high (x : Bits) : Selector.val x / 2 = Selector.val (x.drop 1) := by
  cases x with
  | nil => rfl
  | cons b x =>
    have e : bit b < 2 := by cases b <;> decide
    exact (qrAt (Nat.succ_pos 1) e (Nat.add_comm (2*Selector.val x) (bit b))).left.symm
theorem padWalk (d n : Nat) (x t : Bits) (r : Bank) (l : x.length ≤ n) :
    Forge.Walk d 3 step n (desk x t n r)
      (desk [] (rev (Direct.word n (Selector.val x)) t) 0 r) := by
  induction n generalizing x t with
  | zero =>
    cases x with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons _ _ => cases l
  | succ n ih =>
    have e : (x.drop 1).length ≤ n := by
      cases x with
      | nil => exact Nat.zero_le _
      | cons _ _ => exact Nat.le_of_succ_le_succ l
    have u := (one d x t n r).append (ih _ (digit (Selector.val x) 0::t) e)
    rw [Nat.add_comm 1] at u
    rw [Character.wordStep,high,rev]
    exact u
#print axioms one
#print axioms high
#print axioms padWalk
end SatReview.Gen.Hist.VM.Candidate
