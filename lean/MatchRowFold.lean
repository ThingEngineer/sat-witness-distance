import MatchRowStep
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bits (n k m : Nat) := serialize m (fun j => digit n (k+j))
def signs (xs : Signals) (n k : Nat) : Signals :=
  (List.enumFrom k xs).map fun jx => if digit n jx.fst then jx.snd else inv jx.snd
def fold (p : Build Aux 0) (ys : Signals) :=
  ys.foldl (fun (a : Build Aux 0) y => seqB a fun z => majority z y (inv root)) p
def more (p : Build Aux 0) (x : Aux) := seqB p fun z => majority z x (inv root)
theorem bitsStep (n k m : Nat) :
    bits n k (m+1) = digit n k :: bits n (k+1) m := by
  rw [bits,serialize,bits]
  apply congrArg (List.cons (digit n k))
  apply Direct.serialEq
  intro i _
  rw [Nat.add_right_comm k 1 i]
  rfl
theorem signStep (x : Aux) (xs : Signals) (n k : Nat) (h : x.pos = true) :
    signs (x::xs) n k = bitAt x (digit n k)::signs xs n (k+1) := by
  have t : (if digit n k then x else inv x) = bitAt x (digit n k) := by
    cases x with
    | mk j p => cases p with
      | false => cases h
      | true => cases digit n k <;> rfl
  exact congrArg (fun y => y::signs xs n (k+1)) t
#print axioms bitsStep
#print axioms signStep
end SatReview.Gen.Hist.VM.MatchRow
