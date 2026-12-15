import MapRankEnds
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def raw : Forge.Block := ⟨MapRank.code,_,lin 2 3⟩
def cmp := raw ;; wipe 0 ;; wipe 1
theorem traverse (v : Bool) (x y : Bits) (hx : tidy x) (hy : tidy y) (r : Bank) :
    ∃ a b : Bits, a.length ≤ x.length ∧ b.length ≤ y.length ∧
      Route MapRank.code ⟨bit v,desk x y [] r⟩ (2*x.length+3)
        ⟨10,desk a b [flag v (Selector.val x) (Selector.val y)] r⟩ := by
  induction x generalizing v y with
  | nil => exact ⟨[],y.drop 1,Nat.le_refl _,dropAtMost _ _,MapRank.left v y hy r⟩
  | cons a x ih =>
    cases y with
    | nil =>
      exact ⟨x,[],Nat.le_succ _,Nat.le_refl _,(MapRank.right v a x hx r).weaken (Nat.le_add_left _ _)⟩
    | cons b y =>
      match ih (low v a b) y hx.left hy.left with
      | ⟨s,t,i,j,e⟩ =>
        rw [valCons,valCons,reduce,List.length_cons,Nat.mul_succ,Nat.add_comm (2*x.length),Nat.add_assoc]
        exact ⟨s,t,Nat.le_trans i (Nat.le_succ _),Nat.le_trans j (Nat.le_succ _),(more v a b x y r).join e⟩
theorem cmpOk {d : Nat} (i j : Nat) (r : Bank)
    (h : (Forge.binary i).length ≤ d) (l : (Forge.binary j).length ≤ d) :
    Good d cmp (Forge.binary i::Forge.binary j::[]::r) ([]::[]::[decide (i < j)]::r) := by
  let x := Forge.binary i
  let y := Forge.binary j
  have a : flag false (Selector.val x) (Selector.val y) = decide (i < j) := by
    rw [binValue i,binValue j,flag]
    cases decEq i j with
    | isTrue e => rw [if_pos e,e,decide_eq_false (Nat.lt_irrefl _)]
    | isFalse e => rw [if_neg e]
  match traverse false x y (cleanDigits (Nat.le_refl _)) (cleanDigits (Nat.le_refl _)) r with
  | ⟨s,t,u,v,g⟩ =>
    rw [a] at g
    have f : Good d MapRank.raw (x::y::[]::r) (s::t::[decide (i < j)]::r) :=
      ⟨g.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 3)⟩
    exact f.next ((clearAt [] s (t::[decide (i < j)]::r) (Nat.le_trans u h)).next
      (clearAt [[]] t ([decide (i < j)]::r) (Nat.le_trans v l)))
#print axioms traverse
#print axioms cmpOk
end SatReview.Gen.Hist.VM.MapRank
