import Projection
import Quotient
namespace SatReview.Gen

def av (a : Env) (x : Aux) := readW a (liftA x)
theorem readNeg (a : Env) (x : Wire) : readW a (neg x) = !readW a x := by
  have h := readFlip a x true
  cases e : readW a x <;> rw [e] at h <;> exact h

theorem invVal (a : Env) (x : Aux) : av a (inv x) = !av a x := readNeg a (liftA x)

theorem pinTruth (a : Env) (x : Wire) (i : Nat) :
    valid a (force x i).rows ↔ readW a x = true := by
  have h : valid a [⟨x,x,R⟩,⟨x,x,neg R⟩] ↔ readW a x = true := by
    rw [valid,valid,valid]
    unfold value
    rw [readNeg]
    cases readW a x <;> cases readW a R <;> decide
  exact h

theorem linkTruth (a : Env) (x : Wire) (z : Aux) (i : Nat) :
    valid a (link x z i).rows ↔ av a z = !xor2 (av a root) (readW a x) :=
  tableRule a _ _ _ _

theorem majPairTruth (a : Env) (x y z : Aux) (i : Nat) :
    valid a (majPair x y z i).rows ↔
    ((!av a x || !av a y || av a z) && (av a x || av a y || !av a z)) = true := by
  have h : valid a [⟨liftA (inv x),liftA (inv y),liftA z⟩,
      ⟨liftA x,liftA y,liftA (inv z)⟩] ↔
      ((!av a x || !av a y || av a z) && (av a x || av a y || !av a z)) = true := by
    rw [valid,valid,valid,← invVal,← invVal,← invVal]
    unfold value av
    cases readW a (liftA (inv x)) <;> cases readW a (liftA (inv y)) <;>
      cases readW a (liftA z) <;> cases readW a (liftA x) <;> cases readW a (liftA y) <;>
      cases readW a (liftA (inv z)) <;> decide
  exact h

def pairBits (x y z : Bool) := ((!x || !y || z) && (x || y || !z)) = true

theorem tripleBits (x y z r : Bool) :
    (pairBits x y r ∧ pairBits x z r ∧ pairBits y z r) ↔ r = maj x y z := by
  unfold pairBits
  cases x <;> cases y <;> cases z <;> cases r <;> decide

theorem extraLabel (a : Env) (i : Nat) : valid a (special i).rows := by
  have h : value a ⟨liftA (aux i),neg (liftA (aux i)),R⟩ = true := by
    unfold value
    rw [readNeg]
    cases readW a (liftA (aux i)) <;> rfl
  exact ⟨h,True.intro⟩

def majBody (x y z out : Aux) : Build Aux 0 :=
  seqB (majPair x y out) fun _ =>
  seqB (majPair x z out) fun _ =>
  seqB (majPair y z out) fun _ => done out

theorem bodyTruth (a : Env) (x y z out : Aux) (i : Nat) :
    valid a (majBody x y z out i).rows ↔ av a out = maj (av a x) (av a y) (av a z) := by
  have p : valid a (majBody x y z out i).rows ↔
      valid a (majPair x y out i).rows ∧ valid a (majPair x z out i).rows ∧
      valid a (majPair y z out i).rows ∧ True := by
    unfold majBody
    apply peel
    apply peel
    apply validSeq
  have t := tripleBits (av a x) (av a y) (av a z) (av a out)
  have u := majPairTruth a x y out i
  have v := majPairTruth a x z out i
  have w := majPairTruth a y z out i
  constructor
  · intro h
    have q := p.mp h
    exact t.mp ⟨u.mp q.left,v.mp q.right.left,w.mp q.right.right.left⟩
  · intro h
    have q := t.mpr h
    exact p.mpr ⟨u.mpr q.left,v.mpr q.right.left,w.mpr q.right.right,True.intro⟩

theorem majorityTruth (a : Env) (x y z : Aux) (terminal : Bool) (i : Nat) :
    valid a (majority x y z terminal i).rows ↔
      av a (aux i) = maj (av a x) (av a y) (av a z) := by
  have h := bodyTruth a x y z (aux i) (i+1)
  cases terminal with
  | true => exact h
  | false =>
    have q := validSeq a special (majBody x y z) i
    exact ⟨fun e => h.mp (q.mp e).right,fun e => q.mpr ⟨extraLabel a i,h.mpr e⟩⟩

theorem pinnedZero (a : Env) (p : Constants) (i : Nat)
    (h : valid a (force (neg p.zero) i).rows) : readW a p.zero = false := by
  have e := (pinTruth a (neg p.zero) i).mp h
  rw [readNeg] at e
  cases f : readW a p.zero with
  | false => rfl
  | true => rw [f] at e; cases e

#print axioms readNeg
#print axioms invVal
#print axioms pinTruth
#print axioms linkTruth
#print axioms majPairTruth
#print axioms tripleBits
#print axioms extraLabel
#print axioms bodyTruth
#print axioms majorityTruth
#print axioms pinnedZero
end SatReview.Gen

