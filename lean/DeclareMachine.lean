import DeclareSyntax
namespace SatReview.Gen.Hist.VM
open Names
theorem declareRun (w x y : Bits) (R : Bits → Prop) (k : Nat) (hk : 3 ≤ k)
    (cont : ∀ t, Judges (declareState 16 w t y) (allowance t k) (R t)) :
    Judges (declareState 11 w x y) (allowance x k) (declared w.length x R) := by
  induction w generalizing x y k with
  | nil =>
    cases x with
    | nil => exact reject (take1 pc11 [] [] [y,[],[]]) (localCost _ (Nat.le_trans (by decide) hk)) noDeclaration
    | cons b t =>
      have p := take1 pc11 [] (b::t) [y,[],[]]
      cases b with
      | false =>
        exact ((cont t).before (p.join (take0 pc12 [] [t,y,[],[]]))
          (spendFront t false k (by decide))).iff endDeclared.symm
      | true =>
        exact reject (p.join (take0 pc13 [] [t,y,[],[]])) (localCost _ hk) longDeclaration
  | cons a w ih =>
    cases x with
    | nil => exact reject (take1 pc11 (a::w) [] [y,[],[]]) (localCost _ (Nat.le_trans (by decide) hk)) noDeclaration
    | cons b t =>
      cases b with
      | false =>
        have p := (take1 pc11 (a::w) (false::t) [y,[],[]]).join (take0 pc12 (a::w) [t,y,[],[]])
        cases a <;> exact reject p (localCost _ hk) shortDeclaration
      | true =>
        have j := ih t (a::y) (2+k) (Nat.le_trans hk (Nat.le_add_left _ _))
          (fun u => (cont u).before (backDeclared a w u y) (spendTail u k 2))
        exact (j.before (sendDeclared a w t y) (spend t true k (by decide))).iff moreDeclared.symm

def verifies (x w : Bits) := declared w.length x (goodBody w)

theorem satParse (w x : Bits) :
    Judges (declareState 11 w x []) (allowance x 7) (verifies x w) :=
  declareRun w x [] _ 7 (by decide) (fun t =>
    (bodyRun w t t.length (Nat.le_refl _)).before
      (take2 pc16 w t [] [[],[]]) (spendTail t 6 1))

theorem satSplit (x w : Bits) :
    Route satCode (initial 4 (paired x w)) (unpackCost x.length) (declareState 11 w x []) := by
  have l := placed satCode
  unfold satCode at l
  have h := (placedParts l).left
  have a := headerWalk h x.length 0 (x++w) [[],[],[]]
  have b := splitWalk h x w [] [[],[]]
  have z := reverseWalk h (rev x []) w [] [[],[]]
  rw [revLen,List.length_nil,Nat.add_zero,undo] at z
  exact (a.join b).join z
#print axioms declareRun
#print axioms satParse
#print axioms satSplit
end SatReview.Gen.Hist.VM
