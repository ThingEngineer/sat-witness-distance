import Width
namespace SatReview.Gen.Hist
open Names
variable {p : Constants} {a : Env} {m : MapData} {x body : Bus}
  {i w r b t now old : Nat}

theorem tailCorrect (pins : Pins p a) (len : x.length = w)
    (fb : b < 2^w) (ft : t < 2^w)
    (ok : valid a (tailSelect p w b t x body i).rows) :
    let out := (tailSelect p w b t x body i).value
    out.length = w ∧
    (unsigned a x < b → body.length = w → unsigned a out = unsigned a body) ∧
    (b ≤ unsigned a x → t+(unsigned a x-b) < 2^w →
      unsigned a out = t+(unsigned a x-b)) := by
  let d := plus p w x (number p w b) true i
  let z := plus p w d.value.fst (number p w t) false d.next
  let c := choose p w d.value.snd z.value.fst body z.next
  have pieces := (joinValid a d.rows (z.rows ++ c.rows)).mp ok
  have parts := And.intro pieces.left ((joinValid a z.rows c.rows).mp pieces.right)
  have cmp := compareNumber pins len fb parts.left
  have q : unsigned a c.value =
      prefixSum p a (if readW a d.value.snd then z.value.fst else body) false w :=
    chooseValue _ _ _ _ _ _ _ parts.right.right
  refine ⟨chooseLength p d.value.snd z.value.fst body w z.next,?_,?_⟩
  · intro lt bl
    have no : ¬ readW a d.value.snd = true := fun e => Nat.not_le_of_gt lt (cmp.left.mp e)
    rw [if_neg no,sameWidth _ _ _ _ bl] at q
    exact q
  · intro ge sm
    have yes : readW a d.value.snd = true := cmp.left.mpr ge
    have eq : b + unsigned a d.value.fst = unsigned a x := cmp.right yes
    have sub : unsigned a x - b = unsigned a d.value.fst := by rw [← eq,Rank.subtractPrefix]
    have f : unsigned a d.value.fst + t = t+(unsigned a x-b) := by rw [sub,Nat.add_comm]
    have h : unsigned a z.value.fst = unsigned a d.value.fst + t :=
      addNumber pins (plusLength _ _ _ _ _ _) ft parts.right.left (by rw [f]; exact sm)
    have zl : z.value.fst.length = w := plusLength _ _ _ _ _ _
    rw [if_pos yes,sameWidth _ _ _ _ zl,h,f] at q
    exact q

theorem fullFit (s : Step r m now old) (rw' : r ≤ w) (fit : old < 2^w)
    {j : Nat} (h : j < m.kept.length*m.q) : j/m.kept.length < 2^(w-r) := by
  have u := earlyQuot s.left.pos h
  cases s.right with
  | intro t et =>
    have sm : 2^r*m.q < 2^w :=
      Nat.lt_of_le_of_lt (Nat.le.intro et.right.right.symm) fit
    cases Nat.lt_or_ge (j/m.kept.length) (2^(w-r)) with
    | inl e => exact e
    | inr e =>
      have le := Nat.mul_le_mul_left (2^r) (Nat.le_trans e (Nat.le_of_lt u))
      rw [← powJoin,widthSplit rw'] at le
      exact False.elim (Nat.not_le_of_gt sm le)

theorem divideGrows (p : Constants) (w b : Nat) (x : Bus) (i : Nat) :
    i ≤ (divide p w b x i).next := by
  have go (k : Nat) :
      i ≤ (steps (divStep p w b (x.reverse.take w)) ([],number p w 0) k i).next := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      let v := steps (divStep p w b (x.reverse.take w)) ([],number p w 0) k i
      have inc (y z : Bus) (c : Wire) (j : Nat) : j ≤ (choose p w c y z j).next := by
        rw [chooseNext]; exact Nat.le_add_right _ _
      have add (y z : Bus) (j : Nat) : j ≤ (plus p w y z true j).next := by
        rw [plusNext]; exact Nat.le_add_right _ _
      let shifted := (x.reverse.take w).getD k p.zero :: v.value.snd.take (w-1)
      let d := plus p w shifted (number p w b) true v.next
      exact Nat.le_trans ih (Nat.le_trans (add shifted (number p w b) _)
        (inc d.value.fst shifted d.value.snd d.next))
  exact go w

theorem restoreValue (s : Step r m now old) (pos : 0 < i) (pins : Pins p a)
    (rw' : r < w) (fit : old < 2^w) (len : x.length = w) (hj : unsigned a x < now)
    (ok : valid a (restore p w r m x i).rows) :
    (restore p w r m x i).value.length = w ∧
    unsigned a (restore p w r m x i).value = phi r m (unsigned a x) := by
  let b := m.kept.length
  let d := divide p w b x i
  let u := lookup p r d.value.snd m.kept d.next
  let body := u.value ++ d.value.fst.take (w-r)
  let v := tailSelect p w (m.q*b) (m.q*2^r) x body u.next
  have split : valid a (restore p w r m x i).rows ↔
      valid a d.rows ∧ valid a u.rows ∧ valid a v.rows := by
    unfold restore
    apply peel
    apply validSeq
  have parts := split.mp ok
  have dv := quotientCorrect p a w b x i pins.left pins.right s.left.pos
    (fitDivisor rw' s.left.size) len parts.left
  have qr := qrAt s.left.pos dv.right.left dv.right.right
  have rem : unsigned a d.value.snd < b := dv.right.left
  have rl : d.value.snd.length = w := dv.left
  have le := Nat.le_of_lt rw'
  have low := lookupExact (p:=p) (i:=d.next) (x:=d.value.snd) (r:=r) (d:=m.kept)
    (by exact Nat.lt_of_lt_of_le pos (divideGrows p w b x i))
    (by rw [rl]; exact le) (Nat.lt_of_lt_of_le rem s.left.size) (s.left.fit _ rem)
    parts.right.left
  have f : m.q*2^r < 2^w := by
    cases s.right with
    | intro t et =>
      rw [Nat.mul_comm]
      exact Nat.lt_of_le_of_lt (Nat.le.intro et.right.right.symm) fit
  have fb := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m.q s.left.size) f
  have ts := tailCorrect (body:=body) (i:=u.next) pins len fb f parts.right.right
  refine ⟨ts.left,?_⟩
  have qb : m.q*b = m.kept.length*m.q := Nat.mul_comm _ _
  have qt : m.q*2^r = 2^r*m.q := Nat.mul_comm _ _
  cases Nat.lt_or_ge (unsigned a x) (m.kept.length*m.q) with
  | inl lt =>
    have ql : d.value.fst.length = w := quotientSize p w b i x
    have ul : u.value.length = r := low.left
    have bl : body.length = w := by
      rw [show body = u.value ++ d.value.fst.take (w-r) from rfl]
      rw [appendSize,ul,takeSize _ _ (by rw [ql]; exact Nat.sub_le _ _),widthSplit le]
    have qval : unsigned a d.value.fst = unsigned a x / m.kept.length := qr.left
    have rval : unsigned a d.value.snd = unsigned a x % m.kept.length := qr.right
    have val : unsigned a u.value = m.kept.getD (unsigned a d.value.snd) 0 := low.right
    have small : unsigned a d.value.fst < 2^(w-r) := by
      rw [qval]
      exact fullFit s le fit lt
    apply Eq.trans (ts.right.left (by rw [qb]; exact lt) bl)
    rw [show body = u.value ++ d.value.fst.take (w-r) from rfl]
    unfold phi
    rw [if_pos lt,appendWord,ul,truncate _ _ _ small,val,rval,qval,Nat.add_comm]
  | inr ge =>
    have z := Nat.lt_trans (stepBound s hj) fit
    unfold phi at z
    rw [if_neg (fun h => Nat.not_le_of_gt h ge)] at z
    have e := ts.right.right (by rw [qb]; exact ge) (by rw [qb,qt]; exact z)
    apply Eq.trans e
    unfold phi
    rw [if_neg (fun h => Nat.not_le_of_gt h ge),qb,qt]
#print axioms tailCorrect
#print axioms fullFit
#print axioms divideGrows
#print axioms restoreValue
end SatReview.Gen.Hist
