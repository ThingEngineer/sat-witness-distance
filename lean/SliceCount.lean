import SliceCode
namespace SatReview.Gen.Hist.VM
open Names
def rowTime (n : Nat) := 2+(5*n+4)

theorem addCount (x b : Bits) (j d k : Nat) (r : Bank) :
    Route sliceBlock ⟨9,x::[]::b::tally d::tally j::tally k::r⟩ (rowTime (leading x)*j+1)
      ⟨11,x::[]::b::tally (d+(leading x+1)*j)::[]::tally (j+k)::r⟩ := by
  induction j generalizing d k with
  | zero =>
    rw [Nat.zero_add k]
    exact Route.one (Step.take [x,[],b,tally d] [] (tally k::r)
      (show At sliceBlock 9 (.take 4 11 10 10) from rfl))
  | succ j ih =>
    have a := Route.one (Step.take [x,[],b,tally d] (tally (j+1)) (tally k::r)
      (show At sliceBlock 9 (.take 4 11 10 10) from rfl))
    have u := Route.one (Step.put [x,[],b,tally d,tally j] (tally k) r
      (show At sliceBlock 10 (.put 5 false 2) from rfl))
    have v := shiftRoute sliceHeader (roundWalk x b 0 d (tally j::tally (k+1)::r))
    rw [Nat.mul_succ,Nat.add_comm (rowTime (leading x)*j),Nat.add_assoc,
      Nat.mul_succ,Nat.add_comm ((leading x+1)*j),← Nat.add_assoc d,
      Nat.add_comm d (leading x+1),Nat.succ_add (leading x),Nat.succ_add j k]
    exact ((a.join u).join v).join (ih _ (k+1))

def sliceStart (x b : Bits) (j : Nat) (r : Bank) : Config :=
  ⟨0,x::[]::b::tally j::[]::[]::r⟩

def countTime (n j : Nat) := 2*j+1+(5*n+4)+(rowTime n*j+1)
def lengthFor (x : Bits) (j : Nat) := (leading x+1)*(j+1)

theorem countHash (x b : Bits) (j : Nat) (r : Bank) :
    Route sliceBlock (sliceStart x b j r) (countTime (leading x) j)
      ⟨11,x::[]::b::tally (lengthFor x j)::[]::tally j::r⟩ := by
  have a := levelMove x b j 0 ([]::r)
  have v := shiftRoute sliceHeader (roundWalk x b 0 0 (tally j::[]::r))
  rw [lengthFor,Nat.mul_succ,Nat.add_comm ((leading x+1)*j)]
  exact (a.join v).join (addCount x b j (leading x+1) 0 r)
#print axioms addCount
#print axioms countHash
end SatReview.Gen.Hist.VM
