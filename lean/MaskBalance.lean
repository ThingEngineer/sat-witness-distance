import OrthogonalCodes
namespace SatReview.Gen.Hist.Walsh
open Names
theorem diffVanish {a b : Nat} (h : diff a b = num 0) : a = b := by
  cases surplus a b with
  | intro t u =>
    rw [h] at u
    exact u.left.symm.trans u.right

theorem halfZero (x : Z) (h : num 2*x = num 0) : x = num 0 := by
  rw [two,← canon x,addDiff] at h
  have z := diffVanish h
  rw [← twiceN,← twiceN] at z
  have e := Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq z) (by decide))
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq z.symm) (by decide))
  rw [← canon x,e]
  have u := diagDiff 0 0 x.neg
  rw [Nat.zero_add] at u
  exact u

theorem twiceMask (a : Z) (b c : Bool) (r : Nat) :
    num 2*(a*num (bit (c == b)*r)) = a*num r + sign b*((a*sign c)*num r) := by
  have e := fun x : Z => (show (-num 1)*x = -x by rw [nm,om])
  cases b <;> cases c
  · have h : bit (false == false) = 1 := rfl
    rw [h,Nat.one_mul,sign,e,mn,mo,nm,nn,two]
  · have h : bit (true == false) = 0 := rfl
    rw [h,Nat.zero_mul,mz,mz,sign,sign,e,mo,na]
  · have h : bit (false == true) = 0 := rfl
    rw [h,Nat.zero_mul,mz,mz,sign,sign,om,mn,mo,nm,na]
  · have h : bit (true == true) = 1 := rfl
    rw [h,Nat.one_mul,sign,om,mo,two]

variable {X : SignTable} {i m n : Nat} {f : Nat → Z}

theorem maskExtension (a : neutral X n i m f)
    (g : ∀ j, j < i → neutral X n i m (fun t => f t*col X j t)) :
    neutral X n i (m+1) f := by
  intro ps l h
  cases ps with
  | nil => exact a [] (Nat.zero_le _) True.intro
  | cons x ps =>
    cases x with
    | mk j b =>
      have v : ps.length ≤ m := Nat.le_of_succ_le_succ l
      have u := totalCong _ _ n (fun t _ => twiceMask (f t) b (X j t) (mask X t ps))
      have e := g j h.left ps v h.right
      unfold col at e
      rw [totalMul,totalAdd,totalMul,a ps v h.right,e,mz,az] at u
      exact halfZero _ u

theorem fromNeutral (a : neutral X n i 3 (col X i)) (ps : Pattern)
    (l : ps.length ≤ 3) (e : earlier i ps) :
    freqAt X n ((i,true)::ps) = freqAt X n ((i,false)::ps) := by
  have u := totalCong _ _ n (fun t _ => signedMask X t i ps)
  rw [a ps l e,totalAdd,totalNeg,totalNum,totalNum,difference] at u
  exact diffVanish u.symm
#print axioms diffVanish
#print axioms halfZero
#print axioms twiceMask
#print axioms maskExtension
#print axioms fromNeutral
end SatReview.Gen.Hist.Walsh
