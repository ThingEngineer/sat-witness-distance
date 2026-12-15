import ForgeBump
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem incrementOk {i d : Nat} (l : i ≤ d) (w r : Bank) :
    Good d (increment w.length) (w++(binary i::r)) (w++(binary (i+1)::r)) := by
  have u := carryRun w (binary i) 0 r
  rw [upBinary] at u
  exact ⟨u.weaken (Nat.add_le_add_right
    (Nat.mul_le_mul_left 4 (Nat.le_trans (binSize i) l)) 3)⟩

def literalCode (i : Nat) (v : Bool) := put i v ;; spill i 9 ;; eat i
theorem emitAt {n d : Nat} (l : n ≤ d) (x : Lit n) (w u : Bank) (t : Bits) (r : Bank)
    (e : (w++(binary x.idx.val::u)).length = 9) :
    Good d (literalCode w.length x.sign) (w++(binary x.idx.val::(u++(t::r))))
      (w++(binary x.idx.val::(u++(packetWord (signed x) t::r)))) := by
  let f := fun a b => w++(a::(u++(b::r)))
  have z : PairAt w.length 9 f := by
    refine ⟨fun b => ⟨w,u++(b::r),rfl,fun _ => rfl⟩,?_⟩
    intro a
    refine ⟨w++(a::u),r,?_,?_⟩
    · rw [lenCat,List.length_cons] at e ⊢
      exact e
    · intro b
      rw [catLaw]
      rfl
  exact (write d w _ (u++(t::r)) x.sign).next
    ((saveAt z (signed x) t (litBound l x)).next (dropBit d w _ _ x.sign))
#print axioms incrementOk
#print axioms emitAt
end SatReview.Gen.Hist.VM.Forge
