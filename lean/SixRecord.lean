import SixPairs
namespace SatReview.Gen.Hist
open Names
variable {i j l : Nat} {xs ys : Signals} {rs : Rows}

theorem sixEnd (s : Six i j rs xs) : Six i j (rs ++ []) xs := by
  intro k ne
  rw [occNil]
  exact s _ ne

theorem sixBefore {α : Type} [View α] {k : Nat} {p : Build α k} {f : α → Build Signals 0}
    (a : Run allNames i p)
    (b : ∀ j, i ≤ j → ∀ x, InScope allNames j x →
        Six j (f x j).next (f x j).rows (f x j).value) :
    Six i (seqB p f i).next (seqB p f i).rows (seqB p f i).value :=
  sixPrefix (b _ a.grows _ a.out) a.grows a.rows

theorem sixBlock (p : 0 < i) (a : InScope allNames i xs) (ps : Pairs) :
    Six i (terminals xs ps i).next (terminals xs ps i).rows (terminals xs ps i).value := by
  induction ps generalizing i xs with
  | nil => exact sixNil _
  | cons ab ps ih =>
    cases ab with
    | mk u v =>
      have h := available p false
      rw [terminals]
      apply sixBefore (axisScope h (taking a _) u)
      intro j ij x hx
      apply sixBefore (axisScope (h.up ij) (raiseScope (taking (dropping a _) _) ij) v)
      intro k jk y hy
      have ik := Nat.le_trans ij jk
      have xt := raiseScope hx jk
      have t := termRun (h.up ik) xt hy
      have il := Nat.le_trans ik t.grows
      have raw := dropping a (bitsUsed u + bitsUsed v)
      have rest := terminalsRun (h.up il) (raiseScope raw il) ps
      have z := ih (Nat.lt_of_lt_of_le p il) (raiseScope raw il)
      apply sixJoin (pairSix (Nat.lt_of_lt_of_le p ik) xt hy) (sixEnd z) t.grows rest.grows t.rows
      intro n kn nl
      rw [occNil]
      have g := terminalsRun (missFree p (Nat.le_trans ik kn) nl)
        (missScope raw (Nat.le_trans ik kn) il) ps
      exact occFree g.rows (fun _ _ m => m.right)

theorem sixBack (d : Input) : Six (cutoff d) (back d).next (back d).rows (back d).value := by
  have u := rankScope d
  have c := (conversionDet u.right u.left (d.r-1)).run
  exact sixPrefix (sixBlock (Nat.lt_of_lt_of_le u.right c.grows) (reversed c.out) d.axes)
    c.grows c.rows

theorem sixRecord (d : Input) (k : Nat) (h : uses k (record d).value ≠ 0) :
    cutoff d ≤ k ∧ k < (record d).next ∧ uses k (record d).value = 1 ∧
    occ k (record d).rows = 6 := by
  have q := recordSplit d
  rw [q.right.right] at h
  have t := sixBack d k h
  cases globalLayout d with
  | intro _ g =>
    rw [q.left,q.right.left,q.right.right,occJoin,
      occFree g.pre (fun _ _ e => Nat.ne_of_lt (Nat.lt_of_lt_of_le e.left t.left)),Nat.zero_add]
    exact t

#print axioms sixEnd
#print axioms sixBefore
#print axioms sixBlock
#print axioms sixBack
#print axioms sixRecord
end SatReview.Gen.Hist
