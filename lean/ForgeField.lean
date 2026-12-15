import ForgeFilter
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem highEq (ds t z : Bits) : high ds (frame t z) = frame (rev ds t) z := by
  induction ds generalizing t with
  | nil => rfl
  | cons v _ ih => exact ih (v::t)

theorem compactEq (i : Nat) (b : Bool) (t : Bits) :
    compactField i b t = b::packetWord (binary i) t :=
  congrArg (List.cons b) (highEq (binary i) [] t)

def printField (i : Nat) := fork i (fun v => spill i 0 ;; put 0 v ;; wipe i)

theorem printOk {d n : Nat} (l : n ≤ d) (x : Lit n) (a : Bits) (w r : Bank) :
    Good d (printField (w.length+1)) (a::(w++(signed x::r)))
      (compactField x.idx.val x.sign a::(w++([]::r))) := by
  let v := binary x.idx.val
  let F := fun u t => t::(w++(u::r))
  have p : PairAt (w.length+1) 0 F :=
    ⟨fun t => ⟨t::w,r,rfl,fun _ => rfl⟩,fun u => ⟨[],w++(u::r),rfl,fun _ => rfl⟩⟩
  have k : v.length ≤ d := Nat.le_trans (binSize _) (Nat.le_trans (Nat.le_of_lt x.idx.isLt) l)
  rw [compactEq]
  exact chooseBit (a::w) v r x.sign (fun b => spill (w.length+1) 0 ;; put 0 b ;; wipe (w.length+1))
    ((saveAt p v a k).next ((write d [] (packetWord v a) (w++(v::r)) x.sign).next
      (clearAt ((x.sign::packetWord v a)::w) v r k)))
#print axioms highEq
#print axioms compactEq
#print axioms printOk
end SatReview.Gen.Hist.VM.Forge
