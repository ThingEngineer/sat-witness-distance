import TreeScope
namespace SatReview.Gen.Names
variable {S : Zone} {i : Nat} {x y : Aux} {xs ys : Signals}

theorem indicatorRun (h : Free S false i) (a : InScope S i xs) : Run S i (indicator xs) := by
  have f (u : Signals) (hu : InScope S i u) (p : Build Aux 0) (hp : Run S i p) :
      Run S i (u.foldl (fun (acc : Build Aux 0) v =>
        seqB acc fun z => majority z v (inv root)) p) := by
    induction u generalizing p with
    | nil => exact hp
    | cons v vs ih =>
      rw [List.foldl]
      apply ih hu.right
      apply bindRun hp
      intro j ij z hz
      exact majRun (h.up ij) hz (raiseScope (x:=v) hu.left ij) (z:=inv root) (h.up ij).anchor
  cases xs with
  | nil => exact pureRun (x:=root) h.anchor
  | cons x u => exact f u a.right (done x) (pureRun a.left)

theorem signScope (a : InScope S i xs) (n : Nat) : InScope S i (signsFor xs n) := by
  unfold signsFor
  apply everyMap (g:=sees (Under S i)) (everyEnum (xs:=xs) (f:=sees (Under S i)) a)
    (fun jx => if digit n jx.fst then jx.snd else inv jx.snd)
  intro jx e
  cases digit n jx.fst <;> exact e

theorem writeRun (h : Free S false i) (a : InScope S i xs) (b : InScope S i x)
    (row : List Bool) : Run S i (writeRow xs x row) := by
  unfold writeRow
  apply forRun (everyEnum (xs:=xs) (f:=sees (Under S i)) a)
  intro jx e j ij
  let l := if row.getD jx.fst false then jx.snd else inv jx.snd
  have hl : InScope S i (if row.getD jx.fst false then jx.snd else inv jx.snd) := by
    cases row.getD jx.fst false <;> exact e
  apply bindRun (emitRun (x:=inv x) (y:=inv root) (raiseScope b ij) (h.up ij).anchor (raiseScope hl ij))
  intro k jk _ _
  have ik := Nat.le_trans ij jk
  exact emitRun (raiseScope b ik) (y:=root) (h.up ik).anchor (z:=inv l) (raiseScope hl ik)

theorem fixedRun (h : Free S false i) (a : InScope S i xs) (b : Block) :
    Run S i (fixedTable xs b) := by
  unfold fixedTable
  apply bindRun
  · apply repeatRun
    intro _ j ij
    exact specialRun (h.up ij)
  · intro j ij out ho
    apply bindRun
    · apply forRun (everyTrue _)
      intro iy _ k jk
      have ik := Nat.le_trans ij jk
      apply bindRun (indicatorRun (h.up ik) (signScope (raiseScope a ik) iy.fst))
      intro l kl ind hi
      exact writeRun (h.up (Nat.le_trans ik kl)) (raiseScope ho (Nat.le_trans jk kl)) hi iy.snd
    · intro k jk _ _
      exact pureRun (raiseScope ho jk)

theorem timesRun (h : Free S false i) (a : InScope S i x) (b : InScope S i y) :
    Run S i (timesRel x y) := by
  unfold timesRel
  apply bindRun (majRun h a b (z:=inv root) h.anchor)
  intro j ij u hu
  apply bindRun (majRun (h.up ij) (raiseScope a ij) (y:=inv y) (raiseScope b ij)
    (z:=root) (h.up ij).anchor)
  intro k jk v hv
  have ik := Nat.le_trans ij jk
  apply bindRun (majRun (h.up ik) (x:=inv x) (raiseScope a ik) (raiseScope b ik)
    (z:=root) (h.up ik).anchor)
  intro l kl w hw
  exact majRun (h.up (Nat.le_trans ik kl)) (raiseScope hu (Nat.le_trans jk kl))
    (raiseScope hv kl) hw

theorem pairsRun (h : Free S false i) (a : InScope S i xs) (b : InScope S i ys)
    {f : Aux → Aux → Build Aux 0}
    (g : ∀ j, Free S false j → ∀ x y, InScope S j x → InScope S j y → Run S j (f x y)) :
    Run S i (pairsOf f xs ys) := by
  unfold pairsOf
  apply bindRun
  · apply eachRun (F:=sees (Under S i)) (xs:=xs) a
    intro x hx j ij
    apply eachRun (F:=sees (Under S i)) (xs:=ys) b
    intro y hy k jk
    have ik := Nat.le_trans ij jk
    exact g k (h.up ik) x y (raiseScope (x:=x) hx ik) (raiseScope (x:=y) hy ik)
  · intro j _ rows hr
    exact pureRun (everyJoin (xs:=rows) (f:=sees (Under S j)) hr)

theorem axisScope (h : Free S false i) (a : InScope S i xs) (bs : Axis) :
    Run S i (axisRun xs bs) := by
  induction bs generalizing xs i with
  | nil => exact pureRun (x:=[root]) ⟨h.anchor,True.intro⟩
  | cons b bs ih =>
    rw [axisRun]
    apply bindRun (fixedRun h (taking a b.width) b)
    intro j ij u hu
    cases bs.isEmpty
    · rw [if_neg (by decide)]
      apply bindRun (ih (h.up ij) (raiseScope (dropping a b.width) ij))
      intro k jk v hv
      exact pairsRun (h.up (Nat.le_trans ij jk)) (raiseScope hu jk) hv
        (fun _ e _ _ t r => timesRun e t r)
    · exact pureRun hu

theorem terminalsRun (h : Free S false i) (a : InScope S i xs) (ps : Pairs) :
    Run S i (terminals xs ps) := by
  induction ps generalizing xs i with
  | nil => exact pureRun (x:=([] : Signals)) True.intro
  | cons ab ps ih =>
    cases ab with
    | mk u v =>
      rw [terminals]
      apply bindRun (axisScope h (taking a _) u)
      intro j ij x hx
      apply bindRun (axisScope (h.up ij) (raiseScope (taking (dropping a _) _) ij) v)
      intro k jk y hy
      have ik := Nat.le_trans ij jk
      apply bindRun (pairsRun (h.up ik) (raiseScope hx jk) hy
        (f:=fun x y => majority x y root true) (fun _ e _ _ t r => majRun e t r e.anchor true))
      intro l kl here hh
      have il := Nat.le_trans ik kl
      apply bindRun (ih (h.up il) (raiseScope (dropping a _) il))
      intro m lm there ht
      exact pureRun (app (raiseScope hh lm) ht)

theorem convertRun (h : Free S false i) {w : Wire} (a : InScope S i w) :
    Run S i (convert w) := by
  unfold convert after
  apply resetRun
  apply bindRun (specialRun h)
  intro j ij z hz
  apply bindRun (linkRun (h.up ij).anchor (raiseScope a ij) hz)
  intro k jk _ _
  exact pureRun (raiseScope hz jk)

theorem scoringRun (h : Free S false i) {rank : Bus} (a : InScope S i rank)
    (r : Nat) (ps : Pairs) : Run S i (scoring rank r ps) := by
  unfold scoring
  apply bindRun
  · apply stepRun
    · exact True.intro
    intro n j ij acc ha
    apply bindRun (convertRun (h.up ij) (raiseScope (inside a (n+1) h.anchor) ij))
    intro k jk x hx
    exact pureRun ⟨hx,raiseScope ha jk⟩
  · intro j ij u hu
    exact terminalsRun (h.up ij) (reversed hu) ps
#print axioms indicatorRun
#print axioms signScope
#print axioms writeRun
#print axioms fixedRun
#print axioms timesRun
#print axioms pairsRun
#print axioms axisScope
#print axioms terminalsRun
#print axioms convertRun
#print axioms scoringRun
end SatReview.Gen.Names
