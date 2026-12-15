import Local
namespace SatReview.Gen

def preserve (a b : Env) (i : Nat) := ∀ j, j < i → b j = a j
def install (a : Env) (i : Nat) (f : Nat → Bool) : Env :=
  fun j => if j < i then a j else f (j-i)

theorem oldWire (a b : Env) (i : Nat) (h : preserve a b i)
    (x : Wire) (hx : x.id < i) : readW b x = readW a x := by
  unfold readW
  rw [h x.id hx]

theorem installed (a : Env) (i : Nat) (f : Nat → Bool) (j : Nat) :
    install a i f (i+j) = f j := by
  unfold install
  have g : ¬ i+j < i := fun h => Nat.not_le_of_gt h (Nat.le_add_right i j)
  rw [if_neg g, Rank.subtractPrefix]

theorem newCell (a : Env) (i : Nat) (x y c : Wire)
    (hx : x.id < i) (hy : y.id < i) (hc : c.id < i) :
    ∃ b, preserve a b i ∧ valid b (full x y c i).rows := by
  let u := readW a x
  let v := readW a y
  let w := readW a c
  let f : Nat → Bool := fun j =>
    [xor2 u v, sumBit u v w, and2 u v, and2 (xor2 u v) w, carry u v w].getD j false
  let b := install a i f
  have hp : preserve a b i := fun j h => if_pos h
  refine ⟨b,hp,(fullRule b i x y c).mpr ?_⟩
  rw [oldWire a b i hp x hx,oldWire a b i hp y hy,oldWire a b i hp c hc]
  exact ⟨installed a i f 0,installed a i f 1,installed a i f 2,
    installed a i f 3,installed a i f 4⟩

theorem uniqueCell (a b : Env) (i : Nat) (x y c : Wire)
    (hx : x.id < i) (hy : y.id < i) (hc : c.id < i)
    (hp : preserve a b i) (ha : valid a (full x y c i).rows)
    (hb : valid b (full x y c i).rows) : preserve a b (i+5) := by
  have p := (fullRule a i x y c).mp ha
  have q := (fullRule b i x y c).mp hb
  rw [oldWire a b i hp x hx,oldWire a b i hp y hy,oldWire a b i hp c hc] at q
  intro j hj
  cases Nat.lt_or_ge j i with
  | inl lt => exact hp j lt
  | inr ge =>
    cases Nat.le.dest ge with
    | intro d e =>
      rw [← e] at hj
      rw [← e]
      have h : d < 5 := Rank.cancelLt hj
      cases d with
      | zero => exact q.t.trans p.t.symm
      | succ d =>
        cases d with
        | zero => exact q.s.trans p.s.symm
        | succ d =>
          cases d with
          | zero => exact q.u.trans p.u.symm
          | succ d =>
            cases d with
            | zero => exact q.v.trans p.v.symm
            | succ d =>
              cases d with
              | zero => exact q.k.trans p.k.symm
              | succ d =>
                exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))))

#print axioms oldWire
#print axioms installed
#print axioms newCell
#print axioms uniqueCell
end SatReview.Gen

