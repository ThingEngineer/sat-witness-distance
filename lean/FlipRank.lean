import DualAxes
namespace SatReview.Gen.Hist
open Names
def switch (d : Input) (a : Env) : Env :=
  fun k => if k = 0 then !(a k) else if k < cutoff d then a k else !(a k)
def switched (d : Input) : Zone := fun k _ => k = 0 ∨ cutoff d ≤ k
variable {d : Input} {a : Env}

theorem switchZero (d : Input) (a : Env) : switch d a 0 = !(a 0) := by
  unfold switch
  rw [if_pos rfl]
theorem switchHigh (d : Input) (a : Env) (k : Nat) (ge : cutoff d ≤ k) :
    switch d a k = !(a k) := by
  unfold switch
  rw [if_neg (Ne.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (rankScope d).right ge))),if_neg (fun h => Nat.not_le_of_gt h ge)]

theorem switchRoot (d : Input) (a : Env) : av (switch d a) root = !(av a root) := by
  unfold root
  rw [auxRead,auxRead,switchZero]

theorem convFlip (d : Input) (a : Env) (k : Nat) (h : k ≤ d.extra)
    (ok : valid a (conversions (rankBus d.extra) k (cutoff d)).rows) :
    let p := conversions (rankBus d.extra) k (cutoff d)
    valid (switch d a) p.rows ∧ InScope (switched d) p.next p.value := by
  induction k with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ k ih =>
    let p := conversions (rankBus d.extra) k
    let w := (rankBus d.extra).getD (k+1) R
    let f := fun acc : Signals => seqB (convert w) fun x => done (x :: acc)
    let j := (p (cutoff d)).next
    have g : cutoff d ≤ j := (conversionDet (rankScope d).right (rankScope d).left k).run.grows
    have t := (validSeq a p f (cutoff d)).mp ok
    have z := ih (Nat.le_trans (Nat.le_succ _) h) t.left
    have eq : a j = !xor2 (av a root) (readW a w) :=
      (convertValue a w j).mp ((validSeq a (convert w) (fun x => done (x :: (p (cutoff d)).value)) j).mp t.right).left
    have same : readW (switch d a) w = readW a w := by
      have lt : k+1 < d.n := Nat.succ_le_succ h
      have e : switch d a (k+1) = a (k+1) := by
        unfold switch
        rw [if_neg (Nat.succ_ne_zero k),if_pos (Nat.lt_of_lt_of_le lt (cutBound d))]
      exact (rankRead (switch d a) d.extra _ lt).trans (e.trans (rankRead a d.extra _ lt).symm)
    have v : valid (switch d a) (convert w j).rows := by
      apply (convertValue _ _ _).mpr
      rw [switchHigh _ _ j g,eq,switchRoot,same]
      cases av a root <;> cases readW a w <;> rfl
    have l : InScope (switched d) (j+1) (aux j) := ⟨Nat.lt_succ_self _,Or.inr g⟩
    refine ⟨(validSeq _ p f _).mpr ⟨z.left,?_⟩,l,raiseScope z.right (Nat.le_succ j)⟩
    exact (validSeq _ (convert w) (fun x => done (x :: (p (cutoff d)).value)) j).mpr ⟨v,True.intro⟩

theorem backFlip (o : LayoutOK d) (ok : valid a (back d).rows) :
    valid (switch d a) (back d).rows := by
  let c := conversions (rankBus d.extra) (d.r-1)
  let f := fun xs : Signals => terminals xs.reverse d.axes
  have u := (validSeq a c f (cutoff d)).mp ok
  have b : d.r-1 ≤ d.extra := by
    have t := o.fits
    rw [← widthSplit (r:=1) o.pos,Nat.add_comm] at t
    exact Nat.le_of_succ_le_succ t
  have v := convFlip d a _ b u.left
  have h : Free (switched d) false (cutoff d) :=
    ⟨⟨(rankScope d).right,Or.inl rfl⟩,fun _ g => Or.inr g⟩
  have run := terminalsRun (h.up (conversionDet (rankScope d).right (rankScope d).left (d.r-1)).run.grows)
    (reversed v.right) d.axes
  refine (validSeq _ c f _).mpr ⟨v.left,?_⟩
  apply scopeCongr run.rows _ (terminalsDual _ _ _ _ u.right)
  intro k _ e
  cases e with
  | inl z => rw [z];exact (switchZero _ _).symm
  | inr g => exact (switchHigh _ _ _ g).symm

#print axioms switchZero
#print axioms switchHigh
#print axioms switchRoot
#print axioms convFlip
#print axioms backFlip
end SatReview.Gen.Hist
