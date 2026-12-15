import QueryExpand
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def straighten := connect (transfer 7 4) (transfer 4 0)
theorem straightenRun (x h k b : Bits) (r : Bank) :
    Runs straighten (buf [] h k b 0 x r) (moveTime x.length)
      (buf x h k b 0 [] r) := by
  have a := transferRun (i:=7) (j:=4) (fun X Y => []::h::k::b::Y::[]::[]::X::r)
    (fun Y => ⟨[[],h,k,b,Y,[],[]],r,rfl,fun _ => rfl⟩)
    (fun X => ⟨[[],h,k,b],[]::[]::X::r,rfl,fun _ => rfl⟩) x []
  let tail := []::[]::[]::r
  have w := transferRun (i:=4) (j:=0) (fun X Y => Y::h::k::b::X::tail)
    (fun Y => ⟨[Y,h,k,b],tail,rfl,fun _ => rfl⟩)
    (fun X => ⟨[],h::k::b::X::tail,rfl,fun _ => rfl⟩) (rev x []) []
  rw [revLen,List.length_nil,Nat.add_zero,undo] at w
  exact a.thenRun w

def unpackRows := connect expandCode straighten
def expansionTime (s : Nat) := fieldFee s * 3 * s + 1 + moveTime s

theorem unpackRun {n : Nat} (g : CNF n) (a : trueTriples g) (b : Bits) (r : Bank) :
    Runs unpackRows (inlet (compactRows g) b r) (expansionTime (putCNF g []).length)
      (inlet (rowsOf g) b r) := by
  have h := declaredBound g []
  have l := Nat.le_trans (Nat.le_add_left _ (n+2)) (inputMinimum g)
  have v : (stream g).length ≤ (putCNF g []).length := by
    rw [putCNF,unarySize]
    exact Nat.le_trans (streamFit g) (Nat.le_add_left _ _)
  have t := timesOrder v 2
  exact ((expanded (tally n) (tally g.length) b r g a _ h).thenRun
    (straightenRun (stream g) _ _ _ _)).grow
    (Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ l)) (Nat.add_le_add t t))
#print axioms straightenRun
#print axioms unpackRun
end SatReview.Gen.Hist.VM.Query
