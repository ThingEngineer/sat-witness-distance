import ReviseDivide
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def work (a b : Bits) (n k : Nat) (r : Bank) :=
  a::b::[]::[]::tally n::tally k::r
def convert := each 6 (put 4 false)
theorem walk (d : Nat) (a b : Bits) (n k : Nat) (r : Bank) :
    Forge.Walk d 6 (put 4 false) n (Revise.work a b k 0 (Roster.ticks n::r))
      (Revise.work a b (n+k) 0 ([false]::r)) := by
  induction n generalizing k with
  | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    let u := Roster.ticks n
    have p := Forge.write d [a,b,[],[]] (tally k) ([]::u::r) false
    have j := (once [a,b,[],[],tally k,[]] u r p).append (ih (k+1))
    rw [Nat.add_comm 1] at j
    rw [Nat.succ_add]
    exact j
def counter : Piece := ⟨convert.code,Forge.price convert⟩
theorem count (a b : Bits) (n : Nat) (r : Bank) :
    Executes counter (divided a b (Roster.ticks n::r)) (Revise.work a b n 0 ([]::r)) := by
  let x := divided a b (Roster.ticks n::r)
  have l := Character.marks (k:=n) (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  exact Flow.charge (Forge.Walk.exit [a,b,[],[],tally n,[]] [] r (walk (Flow.mass x) a b n 0 r) l)
#print axioms walk
#print axioms count
end SatReview.Gen.Hist.VM.Revise
