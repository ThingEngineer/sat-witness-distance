import ForgeFormat
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def shiftWord (i j : Nat) : Block := ⟨Query.transfer (i+4) (j+4),_,lin 2 1⟩
theorem shiftAt {i j d : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F)
    (a b : Bits) (l : a.length ≤ d) :
    Good d (shiftWord i j) (F a b) (F [] (rev a b)) := by
  have w := liftPair h [[],[],[],[]]
  exact ⟨(transferRun _ w.left w.right a b).grow (Nat.succ_le_succ (Nat.mul_le_mul_left _ l))⟩

def delivered (a : RowsIn) (r : Bank) := waiting a [] ([]::r)
def deliver := shiftWord 10 1

theorem deliverOk {n d : Nat} (l : n ≤ d) (g : CNF n) (r : Bank) :
    Good d deliver (buffer (compactList g []) g.length [] (tally n::r))
      (delivered (compactRows g) r) := by
  let a := compactList g []
  let k := tally g.length
  let F := fun u v => a::v::k::[]::[]::[]::[]::[]::[]::[]::u::r
  have p : PairAt 10 1 F :=
    ⟨fun v => ⟨[a,v,k,[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩,
     fun u => ⟨[a],k::[]::[]::[]::[]::[]::[]::[]::u::r,rfl,fun _ => rfl⟩⟩
  have z := shiftAt p (tally n) [] (Nat.le_trans (Nat.le_of_eq (tallyLen _)) l)
  rw [tallyRev] at z
  exact z
#print axioms shiftAt
#print axioms deliverOk
end SatReview.Gen.Hist.VM.Forge
