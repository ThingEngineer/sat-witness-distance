import ConditionalSigns
namespace SatReview.Gen.Hist.Walsh
open Names
def neutral (X : SignTable) (n i m : Nat) (f : Nat → Z) :=
  ∀ ps : Pattern, ps.length ≤ m → earlier i ps →
    total (fun t => f t * num (mask X t ps)) n = num 0

def form (X : SignTable) (w : Nat → Z) (d t : Nat) :=
  total (fun i => w i * col X i t) d

variable {X : SignTable} {n d i m : Nat} {f g : Nat → Z}

theorem columnNeutral (a : fourWise n d X) (h : i < d) :
    neutral X n i 3 (col X i) := by
  intro ps l e
  have k := totalCong _ _ n (fun t _ => signedMask X t i ps)
  rw [totalAdd,totalNeg,totalNum,totalNum] at k
  have v : sumFirst (fun t => mask X t ((i,true)::ps)) n =
      sumFirst (fun t => mask X t ((i,false)::ps)) n := a _ h ps l e
  rw [v,na] at k
  exact k

theorem meanZero (a : neutral X n i m f) : total f n = num 0 := by
  have u := a [] (Nat.zero_le _) True.intro
  exact (totalCong _ _ n (fun t _ => (mo (f t)).symm)).trans u

theorem constantTimes (a : neutral X n i m f) (c : Z) :
    neutral X n i m (fun t => c*f t) := by
  intro ps l e
  have u := totalCong _ _ n (fun t _ => ma c (f t) (num (mask X t ps)))
  rw [totalMul,a ps l e,mz] at u
  exact u

theorem addNeutral (a : neutral X n i m f) (b : neutral X n i m g) :
    neutral X n i m (fun t => f t + g t) := by
  intro ps l e
  have u := totalCong _ _ n (fun t _ => distR (f t) (g t) (num (mask X t ps)))
  rw [totalAdd,a ps l e,b ps l e,az] at u
  exact u

theorem appendSign {j : Nat} (a : neutral X n i (m+1) f) (h : j < i) :
    neutral X n i m (fun t => f t*col X j t) := by
  intro ps l e
  have s (t : Nat) : (f t*col X j t)*num (mask X t ps) =
      f t*num (mask X t ((j,true)::ps)) + -(f t*num (mask X t ((j,false)::ps))) := by
    rw [ma,signedMask,dist,mn]
  have u := totalCong _ _ n (fun t _ => s t)
  have z (b : Bool) := a ((j,b)::ps) (Nat.succ_le_succ l) ⟨h,e⟩
  rw [totalAdd,totalNeg,z,z,na] at u
  exact u

theorem appendForm (a : neutral X n i (m+1) f) (w : Nat → Z) {k : Nat} (h : k ≤ i) :
    neutral X n i m (fun t => f t * form X w k t) := by
  induction k with
  | zero =>
    intro ps _ _
    have e (t : Nat) : f t * form X w 0 t * num (mask X t ps) = num 0 := by
      rw [form,total,mz,zm]
    exact (totalCong _ _ n (fun t _ => e t)).trans ((totalConst _ _).trans (mz _))
  | succ k ih =>
    have u := addNeutral (ih (Nat.le_of_succ_le h)) (constantTimes (appendSign a h) (w k))
    intro ps l e
    have z (t : Nat) : f t * form X w (k+1) t =
        f t * form X w k t + w k * (f t * col X k t) := by
      rw [form,total,dist,rot (f t) (w k)]; rfl
    exact (totalCong _ _ n (fun t _ => congrArg (fun r => r*num (mask X t ps)) (z t))).trans (u ps l e)
#print axioms columnNeutral
#print axioms meanZero
#print axioms constantTimes
#print axioms addNeutral
#print axioms appendSign
#print axioms appendForm
end SatReview.Gen.Hist.Walsh
