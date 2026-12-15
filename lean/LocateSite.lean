import PhysicalSum
namespace SatReview.Gen.Hist
open Names
-- Locate the j-th pair and certify what every other scored wire reads.
structure Located (d : Input) (p j lo hi : Nat) (s : PairSite) : Prop where
  ok : SiteOK d (p*j) s
  width : s.width = p
  low : lo ≤ s.start
  high : s.output.next ≤ hi
  other : ∀ k, lo ≤ k → k < hi → (k < s.start ∨ s.output.next ≤ k) →
    ∃ r, j ≠ r ∧ readsOnly d p r k

variable {d : Input} {p b i : Nat} {xs : Signals} {ps : Pairs}

theorem locateInTail (o : LayoutOK d) (a : SiteTail d p b i xs ps)
    (j : Nat) (lo : b ≤ j) (hi : j < b+ps.length) :
    ∃ s : PairSite, (s.x,s.y) ∈ ps ∧ Located d p j i (terminals xs ps i).next s := by
  induction ps generalizing b i xs with
  | nil => exact False.elim (Nat.not_le_of_gt hi lo)
  | cons xy ps ih =>
    cases xy with
    | mk x y =>
      let _site : PairSite := ⟨i,xs,x,y⟩
      have v := splitTail a
      rw [tailLen] at hi
      cases Nat.lt_or_ge b j with
      | inl l =>
        cases ih v.right.right l hi with
        | intro s h =>
          have z := h.right
          refine ⟨s,List.Mem.tail _ h.left,z.ok,z.width,Nat.le_trans (siteEnd v.left) z.low,z.high,?_⟩
          intro k kl kh e
          cases Nat.lt_or_ge k _site.output.next with
          | inr g => exact z.other k g kh e
          | inl g => exact ⟨b,Ne.symm (Nat.ne_of_lt l),siteReads o v.left v.right.left kl g⟩
      | inr l =>
        have eq := Nat.le_antisymm l lo
        rw [eq]
        refine ⟨_site,List.Mem.head _,v.left,v.right.left,Nat.le_refl _,tailEnd v.right.right,?_⟩
        intro k kl kh e
        have g : _site.output.next ≤ k :=
          e.elim (fun h => False.elim (Nat.not_le_of_gt h kl)) id
        cases tailOwner o v.right.right g kh with
        | intro r w => exact ⟨r,Nat.ne_of_lt w.left,w.right.right⟩

theorem locateSite (a : PackedPairs d p) (j : Nat) (h : j < d.axes.length) :
    ∃ s : PairSite, (s.x,s.y) ∈ d.axes ∧
      Located d p j (converted d).next (record d).next s := by
  rw [(recordSplit d).right.left]
  exact locateInTail a.layout (initialTail a.layout a.widths) j (Nat.zero_le j)
    (by rw [Nat.zero_add]; exact h)
#print axioms locateInTail
#print axioms locateSite
end SatReview.Gen.Hist
