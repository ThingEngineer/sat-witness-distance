import InterpreterCode
namespace SatReview.Gen.Hist.VM
open Names
def stored (a : Nat → Nat) (s : State) (b : Bits) (r : Bank) : Config :=
  ⟨a s.pc,b::s.left::s.right::r⟩

inductive Returns (out : Ports) (r : Bank) : Bool × Bits → Config → Prop where
  | fault (t x y : Bits) : Returns out r (false,[]) ⟨out.fault,t::x::y::r⟩
  | exit (v : Bool) (t x y : Bits) : Returns out r (v,x) ⟨out.exit v,t::x::y::r⟩

variable {P : Listing} {a : Nat → Nat} {out : Ports} {q : Nat}
theorem skipBit (h : At P q (.take 0 out.fault (q+1) (q+1))) (b : Bool) (t : Bits) (r : Bank) :
    Route P ⟨q,(b::t)::r⟩ 1 ⟨q+1,t::r⟩ := by
  cases b <;> exact take0 h _ _

theorem doPush {d v : Bool} {j : Nat}
    (h : At P q (dispatch a out q (.push d v j)))
    (g : At P (q+1) (liftOp a out (.push d v j))) (s : State) (b : Bool) (t : Bits) (r : Bank) :
    Route P ⟨q,(b::t)::s.left::s.right::r⟩ 2
      (stored a (nextState s b (.push d v j)) t r) := by
  have u := skipBit (out:=out) h b t (s.left::s.right::r)
  cases d with
  | false => exact u.join (put1 g t s.left (s.right::r))
  | true => exact u.join (put2 g t s.left s.right r)

theorem popMap (a : Nat → Nat) (x : Bits) (e z o : Nat) :
    popNext x (a e) (a z) (a o) = a (popNext x e z o) := by
  cases x with
  | nil => rfl
  | cons v t => cases v <;> rfl

theorem doPop {d : Bool} {e z o : Nat}
    (h : At P q (dispatch a out q (.pop d e z o)))
    (g : At P (q+1) (liftOp a out (.pop d e z o))) (s : State) (b : Bool) (t : Bits) (r : Bank) :
    Route P ⟨q,(b::t)::s.left::s.right::r⟩ 2
      (stored a (nextState s b (.pop d e z o)) t r) := by
  have u := skipBit (out:=out) h b t (s.left::s.right::r)
  cases d with
  | false =>
    have v := take1 (e:=a e) (z:=a z) (o:=a o) g t s.left (s.right::r)
    rw [popMap] at v
    exact u.join v
  | true =>
    have v := take2 (e:=a e) (z:=a z) (o:=a o) g t s.left s.right r
    rw [popMap] at v
    exact u.join v

theorem doToss {z o : Nat}
    (h : At P q (dispatch a out q (.toss z o))) (s : State) (b : Bool) (t : Bits) (r : Bank) :
    Route P ⟨q,(b::t)::s.left::s.right::r⟩ 2
      (stored a (nextState s b (.toss z o)) t r) := by
  have u := take0 (e:=out.fault) (z:=a z) (o:=a o) h (b::t) (s.left::s.right::r)
  cases b <;> exact u.weaken (Nat.le_succ 1)
#print axioms skipBit
#print axioms doPush
#print axioms popMap
#print axioms doPop
#print axioms doToss
end SatReview.Gen.Hist.VM
