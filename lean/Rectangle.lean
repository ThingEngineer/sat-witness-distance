import GridSum
namespace SatReview.Gen.Hist
open Names
def mix (n x y : Nat) := (x/n)*n + y%n
def rectangle (P n : Nat) (j : Nat) : Box :=
  let x := j/P
  let y := j%P
  ⟨x,mix n x y,mix n y x,y⟩

theorem mixedSum (h : Nat → Nat) (m n : Nat) (pos : 0 < n) :
    sumFirst (fun x => sumFirst (fun y => h (mix n x y)) (m*n)) (m*n) =
    m*n * sumFirst h (m*n) := by
  let row := fun i => sumFirst (fun j => h (i*n+j)) n
  have line (x : Nat) :
      sumFirst (fun y => h (mix n x y)) (m*n) = m * row (x/n) := by
    exact (quotientSum (fun _ j => h (x/n*n+j)) m n pos).trans (addConst _ _)
  have l := sumCongr _ _ (m*n) (fun i _ => line i)
  rw [l,scaleSum]
  have col : sumFirst (fun x => row (x/n)) (m*n) = n * sumFirst h (m*n) := by
    have u := quotientSum (fun i _ => row i) m n pos
    refine u.trans ?_
    rw [gridSum h]
    exact (sumCongr _ (fun i => n*row i) m (fun i _ => addConst (row i) n)).trans
      (scaleSum row n m)
  rw [col,Rank.reassoc]

theorem rectBalance (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    Balanced (m*n) (m*n) (rectangle (m*n) n) := by
  let P := m*n
  have pos := Nat.mul_pos hm hn
  refine ⟨pos,?_⟩
  intro h
  have first : sumFirst (fun i => h (i/P)) (P*P) = P*sumFirst h P := by
    refine (quotientSum (fun x _ => h x) P P pos).trans ?_
    exact (sumCongr _ (fun i => P*h i) P (fun i _ => addConst (h i) P)).trans (scaleSum h P P)
  have last : sumFirst (fun i => h (i%P)) (P*P) = P*sumFirst h P :=
    (quotientSum (fun _ y => h y) P P pos).trans (addConst _ _)
  have upper : sumFirst (fun i => h (mix n (i/P) (i%P))) (P*P) = P*sumFirst h P :=
    (quotientSum (fun x y => h (mix n x y)) P P pos).trans (mixedSum h m n hn)
  have lower : sumFirst (fun i => h (mix n (i%P) (i/P))) (P*P) = P*sumFirst h P :=
    (quotientSum (fun x y => h (mix n y x)) P P pos).trans
      ((transpose (fun x y => h (mix n y x)) P P).trans (mixedSum h m n hn))
  unfold rectangle four
  dsimp only
  rw [addSums,addSums,addSums]
  have add {x y u v : Nat} (a : x = y) (b : u = v) : x+u = y+v := by rw [a,b]
  have e : P*sumFirst h P+P*sumFirst h P = P*(sumFirst h P+sumFirst h P) :=
    (Nat.mul_add _ _ _).symm
  exact (add ((add first last).trans e) ((add upper lower).trans e)).trans
    (Nat.mul_add _ _ _).symm

#print axioms mixedSum
#print axioms rectBalance
end SatReview.Gen.Hist
