import HighDigit
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {a : Env} {x y : Axis}
def converted (d : Input) := conversions (rankBus d.extra) (d.r-1) (cutoff d)
def addressBus (d : Input) := (converted d).value.reverse
def firstAxis (d : Input) (x : Axis) :=
  axisRun ((addressBus d).take (bitsUsed x)) x (converted d).next
def secondAxis (d : Input) (x y : Axis) :=
  axisRun (((addressBus d).drop (bitsUsed x)).take (bitsUsed y)) y (firstAxis d x).next
def tiles (d : Input) (x y : Axis) :=
  patch (firstAxis d x).value (secondAxis d x y).value (secondAxis d x y).next

structure Slice (d : Input) (x y : Axis) (a : Env) : Prop where
  conv : valid a (converted d).rows
  fst : valid a (firstAxis d x).rows
  snd : valid a (secondAxis d x y).rows
  tile : valid a (tiles d x y).rows

theorem scoreSplit (e : d.axes = [(x,y)]) :
    (record d).next = (tiles d x y).next ∧
    (record d).value = (tiles d x y).value ++ [] ∧
    ∀ a, valid a (back d).rows → Slice d x y a := by
  rw [(recordSplit d).right.left,(recordSplit d).right.right]
  unfold back
  rw [e]
  refine ⟨rfl,rfl,?_⟩
  intro a h
  have t := (joinValid a (converted d).rows
    ((firstAxis d x).rows ++ ((secondAxis d x y).rows ++
      ((tiles d x y).rows ++ ([] ++ []))))).mp h
  have v := (joinValid _ _ _).mp t.right
  have w := (joinValid _ _ _).mp v.right
  exact ⟨t.left,v.left,w.left,((joinValid _ _ _).mp w.right).left⟩

def evenScore (d : Input) (t : Nat) := scoreEnv d (2*t)

theorem evenRoot (o : LayoutOK d) (t : Nat) : evenScore d t 0 = false := by
  have l := lowParts false t
  have el : bit false+2*t = 2*t := Nat.zero_add _
  rw [el] at l
  exact ((evalValid o.axis (2*t)).left 0 (rankScope d).right).trans l.right

theorem evenConverted (o : LayoutOK d) (t j : Nat) (lt : j < d.r-1) :
    evenScore d t (cutoff d+j) = !xor2 false (digit t j) := by
  have u := evalValid o.axis (2*t)
  have w := (validSeq _ (conversions (rankBus d.extra) (d.r-1))
    (fun xs => terminals xs.reverse d.axes) (cutoff d)).mp u.right
  have b : d.r-1 ≤ d.extra := by
    have h := o.fits
    rw [← widthSplit (r:=1) o.pos,Nat.add_comm] at h
    exact Nat.le_of_succ_le_succ h
  have q : j+1 < d.n := Nat.succ_le_succ (Nat.lt_of_lt_of_le lt b)
  have v : evenScore d t (j+1) = digit t j := by
    have l := lowParts false t
    have el : bit false+2*t = 2*t := Nat.zero_add _
    rw [el] at l
    unfold evenScore
    rw [u.left _ (Nat.lt_of_lt_of_le q (cutBound d))]
    unfold asBit digit
    rw [shiftSplit,l.left]
  rw [convBit d (evenScore d t) _ b w.left _ lt,evenRoot o,v]

#print axioms scoreSplit
#print axioms evenRoot
#print axioms evenConverted
end SatReview.Gen.Hist
