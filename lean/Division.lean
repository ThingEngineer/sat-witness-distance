import Digits
namespace SatReview.Gen

-- The restoring division step uses both the emitted subtractor and
-- the emitted multiplexer. No assumptions about unselected output bits.
theorem remChoice (b u diff : Nat) (ge : Bool) (small : u < b+b)
    (test : ge = true ↔ b ≤ u) (eq : ge = true → b+diff = u) :
    (if ge then diff else u) < b ∧
    b*bit ge + (if ge then diff else u) = u := by
  cases ge with
  | false =>
    have h : u < b := by
      cases Nat.lt_or_ge u b with
      | inl hl => exact hl
      | inr hl => cases test.mpr hl
    exact ⟨h,Nat.zero_add _⟩
  | true =>
    have v := eq rfl
    rw [← v] at small
    have q : b*bit true = b := Nat.mul_one _
    rw [q]
    exact ⟨Rank.cancelLt small,v⟩

structure Ready (p : Constants) (a : Env) (w b : Nat) : Prop where
  one : readW a p.one = true
  pos : 0 < b
  fit : 2*b ≤ 2^w
  divisor : prefixSum p a (number p w b) false w = b
  initial : unsigned a (number p w 0) = 0
  len : (number p w 0).length = w

theorem advance (p : Constants) (a : Env) (w b : Nat) (ready : Ready p a w b)
    (x : Wire) (rem : Bus) (i : Nat) (len : rem.length = w) (hr : unsigned a rem < b)
    (ok : valid a (divStep p w b [x] 0 ([],rem) i).rows) :
    let res := (divStep p w b [x] 0 ([],rem) i).value
    res.snd.length = w ∧ unsigned a res.snd < b ∧
    b * unsigned a res.fst + unsigned a res.snd = bit (readW a x) + 2*unsigned a rem := by
  let u := x :: rem.take (w-1)
  let sub := plus p w u (number p w b) true
  let trial := (sub i).value
  let pick := choose p w trial.snd trial.fst u
  let out := (pick (sub i).next).value
  have t := (validSeq a sub (fun q =>
    seqB (choose p w q.snd q.fst u) (fun v => done ([q.snd],v))) i).mp ok
  have v := (validSeq a pick (fun z => done ([trial.snd],z)) (sub i).next).mp t.right
  have cmp := compareCorrect p a u (number p w b) w i ready.one t.left
  have hs := shiftedWord a x rem w b len hr ready.fit
  have hu : prefixSum p a u false w = unsigned a u := sameWidth p a u w hs.left
  rw [ready.divisor,hu] at cmp
  have e := chooseValue a p trial.snd trial.fst u w (sub i).next v.left
  have sel : unsigned a out =
      (if readW a trial.snd then unsigned a trial.fst else unsigned a u) := by
    rw [e]
    cases readW a trial.snd with
    | false => exact hu
    | true => exact sameWidth p a trial.fst w (plusLength p u (number p w b) true w i)
  have sb : unsigned a u < b+b := by
    have shift : unsigned a u = bit (readW a x) + 2*unsigned a rem := hs.right
    rw [shift]
    exact shiftBound _ _ hr _
  have q := remChoice b (unsigned a u) (unsigned a trial.fst)
    (readW a trial.snd) sb cmp.left cmp.right
  have qbit : unsigned a [trial.snd] = bit (readW a trial.snd) := rfl
  have final : b*unsigned a [trial.snd] + unsigned a out =
      bit (readW a x) + 2*unsigned a rem := by
    rw [qbit,sel,q.right]
    exact hs.right
  exact ⟨chooseLength p trial.snd trial.fst u w (sub i).next,
    (by have hlo : unsigned a out < b := by rw [sel]; exact q.left
        exact hlo),final⟩

def scanned (p : Constants) (a : Env) (rev : Bus) : Nat → Nat
  | 0 => 0
  | j+1 => bit (readW a (rev.getD j p.zero)) + 2*scanned p a rev j

theorem combineDigits (b q r d s x : Nat) (h : b*d+s = x+2*r) :
    b*(d+2*q)+s = x+2*(b*q+r) := by
  rw [Nat.mul_add,Nat.add_right_comm _ _ s,h,Nat.mul_add 2 (b*q),
      ← Rank.reassoc b 2 q,Nat.mul_comm b 2,Rank.reassoc 2 b q,
      Nat.add_assoc x,Nat.add_comm (2*r)]

theorem divideLoop (p : Constants) (a : Env) (w b : Nat) (ready : Ready p a w b)
    (rev : Bus) (j i : Nat)
    (ok : valid a (steps (divStep p w b rev) ([],number p w 0) j i).rows) :
    let res := (steps (divStep p w b rev) ([],number p w 0) j i).value
    res.snd.length = w ∧ unsigned a res.snd < b ∧
    b * unsigned a res.fst + unsigned a res.snd = scanned p a rev j := by
  induction j with
  | zero =>
    have e := ready.initial
    have pos := ready.pos
    have h : unsigned a (number p w 0) < b := by rw [e]; exact pos
    exact ⟨ready.len,h,(Nat.zero_add _).trans e⟩
  | succ j ih =>
    let pre := steps (divStep p w b rev) ([],number p w 0) j i
    let x := rev.getD j p.zero
    have h := (validSeq a (steps (divStep p w b rev) ([],number p w 0) j)
      (divStep p w b rev j) i).mp ok
    have prev := ih h.left
    have t := advance p a w b ready x pre.value.snd pre.next prev.left prev.right.left h.right
    have e := combineDigits b (unsigned a pre.value.fst) _ _ _ _ t.right.right
    have old : b*unsigned a pre.value.fst + unsigned a pre.value.snd = scanned p a rev j :=
      prev.right.right
    rw [old] at e
    exact ⟨t.left,t.right.left,e⟩

#print axioms remChoice
#print axioms advance
#print axioms combineDigits
#print axioms divideLoop
end SatReview.Gen

