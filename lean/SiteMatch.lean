import PairSite
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {o i t u : Nat} {s : PairSite}

theorem siteLeft (a : SiteOK d o s) (l : LayoutOK d)
    (h : agreeBits (bitsUsed s.x) o t u) :
    matchesAxis (evenScore d t) (evenScore d u) s.start (s.bus.take (bitsUsed s.x)) s.x := by
  have b := Nat.le_trans (Nat.le_add_right (bitsUsed s.x) (bitsUsed s.y)) a.enough
  exact isolatedAxis a.bus.pos ((evenRoot l t).trans (evenRoot l u).symm)
    (windowMatch a.bus l b h) a.shapes.left (Nat.le_of_eq (takeLen _ _ b).symm)
    (a.leftRows t) (a.leftRows u)

theorem siteRight (a : SiteOK d o s) (l : LayoutOK d)
    (h : agreeBits (bitsUsed s.y) (o+bitsUsed s.x) t u) :
    matchesAxis (evenScore d t) (evenScore d u) s.leftRun.next
      ((s.bus.drop (bitsUsed s.x)).take (bitsUsed s.y)) s.y := by
  have b := dropEnough (k:=bitsUsed s.x) (n:=bitsUsed s.y) s.bus a.enough
  have w := windowDrop a.bus (bitsUsed s.x) (siteGrows a).left
  exact isolatedAxis w.pos ((evenRoot l t).trans (evenRoot l u).symm)
    (windowMatch w l b h) a.shapes.right (Nat.le_of_eq (takeLen _ _ b).symm)
    (a.rightRows t) (a.rightRows u)

theorem siteMatch (a : SiteOK d o s) (l : LayoutOK d) (h : agreeBits s.width o t u)
    (lo : s.start ≤ i) (hi : i < s.output.next) : evenScore d t i = evenScore d u i := by
  have x := siteLeft a l (t:=t) (u:=u)
    (fun j r => h j (Nat.lt_of_lt_of_le r (Nat.le_add_right _ _)))
  have y := siteRight a l (t:=t) (u:=u) (by
    intro j r
    rw [Nat.add_assoc]
    exact h _ (Nat.add_lt_add_left r _))
  cases Nat.lt_or_ge i s.leftRun.next with
  | inl b => exact x.left _ lo b
  | inr b =>
    cases Nat.lt_or_ge i s.rightRun.next with
    | inl c => exact y.left _ b c
    | inr c =>
      cases siteIndex s c hi with
      | intro j r => cases r with
        | intro k q =>
          have e : av (evenScore d t) (s.leftRun.value.getD j root) =
              av (evenScore d u) (s.leftRun.value.getD j root) := x.right j
          have f : av (evenScore d t) (s.rightRun.value.getD k root) =
              av (evenScore d u) (s.rightRun.value.getD k root) := y.right k
          rw [q.right.right,PairSite.cell,(patchIndex q.left q.right.left (a.cells t)).right,
            (patchIndex q.left q.right.left (a.cells u)).right,e,f,evenRoot l,evenRoot l]
#print axioms siteLeft
#print axioms siteRight
#print axioms siteMatch
end SatReview.Gen.Hist
