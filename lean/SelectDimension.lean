import SelectStage
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
def bump := connect (loadBits 5 [true,true]) (connect addCode reuse)
def plusThree (a : Bits) := added a [true,true] false
def bumpTime (u : Nat) := 2+(addTime u+reuseTime u)

theorem plusVal (a : Bits) : val (plusThree a) = val a+3 := by
  rw [plusThree,addedVal]
  rfl

theorem plusClean {a : Bits} (l : tidy a) : tidy (plusThree a) :=
  cleanSum l (show tidy [true,true] from ⟨⟨True.intro,fun _ => rfl⟩,fun _ => rfl⟩) _

theorem plusSize {a : Bits} {k : Nat} (l : a.length ≤ k) (e : 2 ≤ k) :
    (plusThree a).length ≤ k+1 := sumSize (b:=[true,true]) l e _

theorem bumpRun (h : Head) (r : Bank) (n k u : Nat) (a : Bits)
    (l : a.length ≤ k) (e : 2 ≤ k) (z : k+1 ≤ u) :
    Runs bump (work h a [] n 0 r) (bumpTime u) (work h (plusThree a) [] n 0 r) := by
  let v := tally n::([] : Bits)::r
  let b := plusThree a
  have s := Nat.le_of_succ_le z
  have g := Nat.le_trans l s
  have i := loadRun [h.x,h.y,h.tape,h.level,a] ([]::[]::v) [true,true]
  have p := adderRun h a [true,true] v u g (Nat.le_trans e s)
  have m := moveB h [] (rev b []) v
  rw [revLen,List.length_nil,Nat.add_zero,undo] at m
  have t := restoreCount h b r 0 n
  rw [Nat.zero_add n] at t
  have c := Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.le_trans (plusSize l e) z))
  have d : Runs reuse (work h a b n 0 r) (reuseTime u) (work h b [] n 0 r) :=
    ((((forgetA h a b v).join (saveB h b [] v)).join m).join t).weaken
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ g) c) c) (Nat.succ_pos _))
  exact i.thenRun (p.thenRun d)

def dimBits (n : Nat) := raised n [true] 8

theorem dimValue (N M : Nat) : val (dimBits (N+2+M)) = Walsh.dimension N M := by
  rw [dimBits,raisedVal,show val [true] = 1 from rfl,Nat.one_mul]
  rfl

def horner (n : Nat) (a : Bits) := raised n (plusThree a) 8
def term (n : Nat) := horner n (horner n (dimBits n))
def rowBits (n : Nat) := true::term n

theorem hornerVal (n : Nat) (a : Bits) : val (horner n a) = (val a+3)*n^8 := by
  rw [horner,raisedVal,plusVal]
#print axioms plusVal
#print axioms plusClean
#print axioms plusSize
#print axioms bumpRun
#print axioms dimValue
#print axioms hornerVal
end SatReview.Gen.Hist.VM.Selector
