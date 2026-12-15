import SiteTail
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p b i k : Nat} {xs : Signals} {ps : Pairs} {s : PairSite}

def readsOnly (d : Input) (p j k : Nat) :=
  ∀ t u, agreeBits p (p*j) t u → evenScore d t k = evenScore d u k

theorem siteReads (l : LayoutOK d) (a : SiteOK d (p*b) s) (e : s.width = p)
    (lo : s.start ≤ k) (hi : k < s.output.next) : readsOnly d p b k :=
  fun _ _ h => siteMatch a l (by rw [e]; exact h) lo hi

theorem siteEnd (a : SiteOK d b s) : s.start ≤ s.output.next := by
  have g := siteGrows a
  exact Nat.le_trans g.left (Nat.le_trans g.right.left g.right.right)

theorem tailEnd (a : SiteTail d p b i xs ps) :
    i ≤ (terminals xs ps i).next :=
  (terminalsRun (available a.bus.pos false) a.bus.scope ps).grows

theorem tailLen (b : Nat) (ps : Pairs) (x y : Axis) :
    b+((x,y)::ps).length = b+1+ps.length := by
  rw [List.length_cons,Nat.add_right_comm,Nat.add_succ]

theorem tailOwner (l : LayoutOK d) (a : SiteTail d p b i xs ps)
    (lo : i ≤ k) (hi : k < (terminals xs ps i).next) :
    ∃ j, b ≤ j ∧ j < b+ps.length ∧ readsOnly d p j k := by
  induction ps generalizing b i xs with
  | nil => exact False.elim (Nat.not_le_of_gt hi lo)
  | cons xy ps ih =>
    cases xy with
    | mk x y =>
      let s : PairSite := ⟨i,xs,x,y⟩
      have v := splitTail a
      rw [tailLen]
      cases Nat.lt_or_ge k s.output.next with
      | inl e =>
        exact ⟨b,Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _),
          siteReads l v.left v.right.left lo e⟩
      | inr e =>
        cases ih v.right.right e hi with
        | intro j h => exact ⟨j,Nat.le_trans (Nat.le_succ _) h.left,h.right⟩

theorem totalBits (u : equalWidths p ps) : needs ps = p*ps.length := by
  induction ps with
  | nil => exact (Nat.mul_zero _).symm
  | cons xy ps ih =>
    cases xy with
    | mk x y =>
      have h : bitsUsed x+bitsUsed y = p := u.left
      rw [needs,h,ih u.right,List.length_cons,Nat.mul_succ,Nat.add_comm]
#print axioms siteReads
#print axioms siteEnd
#print axioms tailEnd
#print axioms tailLen
#print axioms tailOwner
#print axioms totalBits
end SatReview.Gen.Hist
