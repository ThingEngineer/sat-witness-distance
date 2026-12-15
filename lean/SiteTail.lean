import SiteMatch
namespace SatReview.Gen.Hist
open Names
-- Width is combined, so the axes need not have the same length.
def equalWidths (p : Nat) (ps : Pairs) :=
  Every (fun a : Axis × Axis => bitsUsed a.fst + bitsUsed a.snd = p) ps

structure SiteTail (d : Input) (p b i : Nat) (xs : Signals) (ps : Pairs) : Prop where
  bus : BusWindow d (p*b) i xs
  enough : needs ps ≤ xs.length
  shapes : completePairs ps
  widths : equalWidths p ps
  rows : ∀ t, valid (evenScore d t) (terminals xs ps i).rows
  outputs : exported d (terminals xs ps i).value

variable {d : Input} {p b i : Nat} {xs : Signals} {ps : Pairs} {x y : Axis}

theorem initialTail (o : LayoutOK d) (e : equalWidths p d.axes) :
    SiteTail d p 0 (converted d).next (addressBus d) d.axes := by
  refine ⟨?_,?_,o.axis.tables,e,?_,?_⟩
  · rw [Nat.mul_zero]; exact startWindow d
  · rw [busSize]; exact o.axis.space
  · intro t
    exact ((validSeq _ (conversions (rankBus d.extra) (d.r-1))
      (fun xs => terminals xs.reverse d.axes) (cutoff d)).mp (evalValid o.axis (2*t)).right).right
  · intro k h
    unfold terminal
    rw [(recordSplit d).right.right]
    exact h

theorem splitExport {xs ys : Signals} (h : exported d (xs ++ ys)) :
    exported d xs ∧ exported d ys := by
  have e (k : Nat) (a : uses k xs + uses k ys ≠ 0) : terminal d k :=
    h k (by rw [usesJoin]; exact a)
  constructor
  · intro k u
    exact e k (fun t => u (Nat.eq_zero_of_le_zero
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq t))))
  · intro k u
    exact e k (fun t => u (Nat.eq_zero_of_le_zero
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq t))))

theorem splitTail (h : SiteTail d p b i xs ((x,y)::ps)) :
    let s : PairSite := ⟨i,xs,x,y⟩
    SiteOK d (p*b) s ∧ s.width = p ∧
      SiteTail d p (b+1) s.output.next (xs.drop s.width) ps := by
  intro s
  let rest := terminals (xs.drop s.width) ps s.output.next
  have l : s.width + needs ps ≤ xs.length := h.enough
  have q : exported d (s.output.value ++ rest.value) := h.outputs
  have a := splitExport q
  have w (t : Nat) : valid (evenScore d t) s.leftRun.rows ∧
      valid (evenScore d t) s.rightRun.rows ∧ valid (evenScore d t) s.output.rows ∧
      valid (evenScore d t) rest.rows := by
    have e := (joinValid (evenScore d t) s.leftRun.rows
      (s.rightRun.rows ++ (s.output.rows ++ (rest.rows ++ [])))).mp (h.rows t)
    have f := (joinValid _ _ _).mp e.right
    have g := (joinValid _ _ _).mp f.right
    exact ⟨e.left,f.left,g.left,((joinValid _ _ _).mp g.right).left⟩
  have r : SiteOK d (p*b) s := ⟨h.bus,Nat.le_trans (Nat.le_add_right _ _) l,h.shapes.left,
    fun t => (w t).left,fun t => (w t).right.left,fun t => (w t).right.right.left,a.left⟩
  have z : s.width = p := h.widths.left
  have g := siteGrows r
  have j : i ≤ s.output.next := Nat.le_trans g.left (Nat.le_trans g.right.left g.right.right)
  refine ⟨r,z,?_,dropEnough xs l,h.shapes.right,h.widths.right,
    fun t => (w t).right.right.right,a.right⟩
  have t := windowDrop h.bus s.width j
  rw [Nat.mul_succ, z]
  rw [z] at t
  exact t
#print axioms initialTail
#print axioms splitExport
#print axioms splitTail
end SatReview.Gen.Hist
