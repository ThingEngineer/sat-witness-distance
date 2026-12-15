import Run
namespace SatReview.Gen.Names
variable {S : Zone} {i : Nat} {x y z : Aux} {xs : Signals}

theorem pairRun (a : InScope S i x) (b : InScope S i y) (c : InScope S i z) :
    Run S i (majPair x y z) := by
  unfold majPair
  apply bindRun (emitRun (x:=inv x) (y:=inv y) a b c)
  intro j ij _ _
  exact emitRun (z:=inv z) (raiseScope a ij) (raiseScope b ij) (raiseScope c ij)

theorem majRun (h : Free S false i) (a : InScope S i x) (b : InScope S i y)
    (c : InScope S i z) (term : Bool := false) : Run S i (majority x y z term) := by
  unfold majority
  apply bindRun
  · cases term
    · exact specialRun h
    · exact ⟨Nat.le_succ _,True.intro,⟨Nat.lt_succ_self _,h.fresh _ (Nat.le_refl _)⟩⟩
  · intro j ij v hv
    apply bindRun (pairRun (raiseScope a ij) (raiseScope b ij) hv)
    intro k jk _ _
    have ik := Nat.le_trans ij jk
    apply bindRun (pairRun (raiseScope a ik) (raiseScope c ik) (raiseScope hv jk))
    intro l kl _ _
    have il := Nat.le_trans ik kl
    have jl := Nat.le_trans jk kl
    apply bindRun (pairRun (raiseScope b il) (raiseScope c il) (raiseScope hv jl))
    intro m lm _ _
    exact pureRun (raiseScope hv (Nat.le_trans jl lm))

theorem coupleRun (h : Free S false i) (s : Bool) (a : InScope S i x) (b : InScope S i y) :
    Run S i (couple s x y) := by
  unfold couple
  apply bindRun (majRun h a b (z:=root) h.anchor)
  intro j ij z hz
  cases s
  · exact pureRun hz
  · rw [if_pos rfl]
    apply bindRun (emitRun (x:=inv x) (y:=inv y) (z:=inv root)
      (raiseScope a ij) (raiseScope b ij) (raiseScope h.anchor ij))
    intro k jk _ _
    have ik := Nat.le_trans ij jk
    apply bindRun (emitRun (raiseScope a ik) (raiseScope b ik) (z:=root) (raiseScope h.anchor ik))
    intro l kl _ _
    exact pureRun (raiseScope hz (Nat.le_trans jk kl))

theorem levelRun {i : Nat} {xs : Signals} (h : Free S false i) (s : Bool) (a : InScope S i xs) :
    Run S i (level s xs) := by
  match xs with
  | [] => exact pureRun a
  | [x] => exact pureRun a
  | x :: y :: ys =>
    rw [level]
    apply bindRun (coupleRun h s (x:=x) (y:=y) a.left a.right.left)
    intro j ij z hz
    apply bindRun (levelRun (h.up ij) s (raiseScope (x:=ys) a.right.right ij))
    intro k jk zs hzs
    exact pureRun ⟨raiseScope hz jk,hzs⟩


theorem treeRun (h : Free S false i) (r : Nat) (s : Bool) (a : InScope S i xs) :
    Run S i (tree r s xs) := by
  unfold tree
  apply bindRun
  · apply resetRun
    apply stepRun a
    intro _ j ij ys hy
    exact levelRun (h.up ij) s hy
  · intro j ij ys hy
    exact pureRun (inside hy 0 (d:=inv root) (raiseScope h.anchor ij))

theorem columnRun (h : Free S false i) (r : Nat) (a : InScope S i xs)
    (f : Nat → Nat) (j : Nat) : Run S i (column r xs f j) := by
  unfold column
  apply treeRun h
  apply everyMap (g:=sees (Under S i)) (everyEnum (xs:=xs) (f:=sees (Under S i)) a)
    (fun ix => if digit (f ix.fst) j then ix.snd else inv root)
  intro ix hx
  cases digit (f ix.fst) j
  · exact h.anchor
  · exact hx

theorem selectionRun (h : Free S false i) (r : Nat) (d : List Nat) :
    Run S i (selection r d) := by
  unfold selection
  apply bindRun
  · apply repeatRun
    intro _ j ij
    exact specialRun (h.up ij)
  · intro j ij leaves hl
    apply bindRun (treeRun (h.up ij) r true hl)
    intro k jk u hu
    have ik := Nat.le_trans ij jk
    have rt : InScope S k root := (h.up ik).anchor
    apply bindRun (emitRun (x:=inv u) hu rt rt)
    intro l kl _ _
    have z : InScope S l (inv root) := raiseScope rt kl
    apply bindRun (emitRun (raiseScope hu kl) z z)
    intro m lm _ _
    have jm := Nat.le_trans jk (Nat.le_trans kl lm)
    have hj := h.up ij
    apply bindRun
    · apply repeatRun
      intro n t mt
      have jt := Nat.le_trans jm mt
      exact columnRun (hj.up jt) r (raiseScope hl jt) _ n
    · intro t mt ins hi
      have jt := Nat.le_trans jm mt
      apply bindRun
      · apply repeatRun
        intro n q tq
        have jq := Nat.le_trans jt tq
        exact columnRun (hj.up jq) r (raiseScope hl jq) _ n
      · intro q tq outs ho
        exact pureRun ⟨raiseScope hi tq,ho⟩
#print axioms pairRun
#print axioms majRun
#print axioms coupleRun
#print axioms levelRun
#print axioms treeRun
#print axioms columnRun
#print axioms selectionRun
end SatReview.Gen.Names
