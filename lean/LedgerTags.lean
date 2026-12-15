import LedgerPattern
namespace SatReview.Gen.Hist.VM.Ledger
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem ownerTags (d : Input) : ∃ g, g 0 = false ∧
    InScope (tagged (Names.close g (cutoff d))) (record d).next (owners d) := by
  cases frontPass d with
  | intro g h =>
    let u := Names.close g (cutoff d)
    let S := localName u (cutoff d)
    have b : Book g (cutoff d) := h.left.book
    have free : Free S false (cutoff d) := scoreFreeNames b
    have rank : InScope S (cutoff d) (front d 1).value := View.move (closeEarlier g _) h.right.right.left
    have sc := scoringRun free rank d.r d.axes
    have tail : InScope S (back d).next (spares (back d).value) :=
      spareScope (raiseScope free.anchor sc.grows) sc.out
    have pre : InScope (tagged u) (cutoff d) (front d 1).rows :=
      View.move (closedFront g (Nat.le_refl _)) h.right.left
    have all : InScope (tagged u) (back d).next
        (slots ((front d 1).rows ++ (back d).rows) (spares (back d).value)) :=
      slotScope (app (raiseScope pre sc.grows) (View.move (closedBack u _ _) sc.rows))
        (View.move (closedBack u _ _) tail)
    have e := recordSplit d
    refine ⟨g,b.zero,?_⟩
    rw [owners,e.right.left,e.left,e.right.right]
    exact all
structure Valid (es : Entries) (a : Env) (c j : Nat) : Prop where
  root : Ledger.find [] (!(a 0)) es = a 0
  odd : ∀ i, Ledger.find (Forge.binary (2*i+1)) (!(a 0)) es = !(a 0)
  early : ∀ i, 0 < i → i < c → Ledger.find (Forge.binary (2*i)) (!(a 0)) es = !(a 0)
  late : ∀ i, c ≤ i → i < j → Ledger.find (Forge.binary (2*i)) (!(a 0)) es = a i
theorem tagEq {es : Entries} {a g : Env} {c j : Nat} (p : Valid es a c j)
    (z : g 0 = false) (h : 0 < c) (x : Wire) (e : InScope (tagged (Names.close g c)) j x) :
    Ledger.find (digitsOf x) (!(a 0)) es = Ballot.guess a c x := by
  have t : Names.close g c x.id = x.plain := e.right
  rw [Ballot.guess,digitsOf,key]
  rw [Names.close] at t
  cases Nat.decEq x.id 0 with
  | isTrue v =>
    rw [if_pos v,v]
    rw [v,if_pos h,z] at t
    rw [← t]
    exact p.root
  | isFalse v =>
    rw [if_neg v]
    cases Nat.lt_or_ge x.id c with
    | inl l =>
      rw [if_pos l]
      cases x.plain
      · exact p.early _ (by cases w : x.id with | zero => exact False.elim (v w) | succ k => exact Nat.succ_pos _) l
      · exact p.odd _
    | inr l =>
      have u := fun b => Nat.not_le_of_gt b l
      rw [if_neg u] at t
      rw [if_neg u,← t]
      exact p.late _ l e.left
#print axioms ownerTags
#print axioms tagEq
end SatReview.Gen.Hist.VM.Ledger
