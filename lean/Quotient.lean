import Constants
namespace SatReview.Gen

theorem getHigh (p : Constants) (xs tail : Bus) (k : Nat) :
    (List.reverseAux xs tail).getD (xs.length+k) p.zero = tail.getD k p.zero := by
  induction xs generalizing tail k with
  | nil => exact congrArg (fun i => tail.getD i p.zero) (Nat.zero_add k)
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact ih (x :: tail) (k+1)

theorem scanWord (p : Constants) (a : Env) (xs tail : Bus) :
    scanned p a (List.reverseAux xs tail) xs.length = unsigned a xs := by
  induction xs generalizing tail with
  | nil => rfl
  | cons x xs ih =>
    have e : List.reverseAux (x :: xs) tail = List.reverseAux xs (x :: tail) := rfl
    have g : (List.reverseAux xs (x :: tail)).getD xs.length p.zero = x :=
      getHigh p xs (x :: tail) 0
    rw [e,List.length_cons,scanned,g,ih,unsigned]

theorem takeExact (xs : Bus) : xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,List.take,ih]

theorem quotientCorrect (p : Constants) (a : Env) (w b : Nat) (x : Bus) (i : Nat)
    (zero : readW a p.zero = false) (one : readW a p.one = true)
    (hb : 0 < b) (fitB : 2*b ≤ 2^w) (len : x.length = w)
    (ok : valid a (divide p w b x i).rows) :
    let qr := (divide p w b x i).value
    qr.snd.length = w ∧ unsigned a qr.snd < b ∧
    b * unsigned a qr.fst + unsigned a qr.snd = unsigned a x := by
  have ready := readyFromPins p a w b zero one hb fitB
  have t := divideLoop p a w b ready (x.reverse.take w) w i ok
  have lr : x.reverse.length = w := (revLength x []).trans len
  have take : x.reverse.take w = x.reverse := by rw [← lr,takeExact]
  have finish : scanned p a (x.reverse.take w) w = unsigned a x := by
    rw [take,← len]
    exact scanWord p a x []
  exact ⟨t.left,t.right.left,t.right.right.trans finish⟩

#print axioms getHigh
#print axioms scanWord
#print axioms takeExact
#print axioms quotientCorrect
end SatReview.Gen

