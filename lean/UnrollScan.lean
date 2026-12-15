import UnrollHead
namespace SatReview.Gen.Hist.VM.Unroll
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pile : List Nat → Bits → Bits
  | [],a => a
  | v::vs,a => pile vs (putNumber v a)

def front (q a k j g i z o x m f : Bits) : Bank :=
  [q,a,[],k,[],[],[],j,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[],[],f]

theorem walkIn {d : Nat} (vs : List Nat) (q a j g i z o x m f t : Bits) (k : Nat) (r : Bank)
    (l : (putList putNumber vs t).length ≤ d) :
    Forge.Walk d 29 Store vs.length
      (front q a (Roster.ticks k) j g i z o x m f ++ (putList putNumber vs t::r))
      (front q (pile vs a) (Roster.ticks (k+vs.length)) j g i z o x m f ++ ((false::t)::r)) := by
  induction vs generalizing k a with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons v vs ih =>
    let s := putList putNumber vs t
    have p : (putNumber v s).length ≤ d := Nat.le_of_succ_le l
    have u := StoreOk q a (Roster.ticks k) j g i z o x m f (Forge.binary v) s r
      (Nat.le_trans (encodedRoom v s) p)
    have b := once (front q a (Roster.ticks k) j g i z o x m f) (putNumber v s) r u
    have h := b.append (ih (putNumber v a) (k+1) (Nat.le_trans (numberMonotone _ _) p))
    rw [Nat.add_comm 1,Nat.succ_add] at h
    exact h
#print axioms walkIn
end SatReview.Gen.Hist.VM.Unroll
