import TapeTMStep
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
def thin : Bits → Bits
  | [] => []
  | [_] => []
  | _::v::t => v::thin t

theorem thinRead (b : Bits) : readBit (thin b) 0 = readBit (b.drop 1) 0 ∧
    (thin b).drop 1 = thin ((b.drop 1).drop 1) := by
  cases b with
  | nil => exact ⟨rfl,rfl⟩
  | cons v b => cases b <;> exact ⟨rfl,rfl⟩

theorem transition {p : Table} {s : Snapshot} {a : Cmd}
    (e : p.get? s.pc = some a) (h : ∀ v, a ≠ .halt v) (t : Nat) (b : Bits) :
    compute p (t+1) s b =
      compute p t (step s (readBit b 0) a) (b.drop 1) := by
  rw [compute,e]
  cases a with
  | halt v => exact False.elim (h v rfl)
  | inspect _ _ _ _ => rfl
  | toss _ _ => rfl

theorem simulate (c : Code) (t : Nat) (s : State) (i j : Nat) (b : Bits) :
    compute (emit 0 c) (loc t) (encode s i j) b = execute c t s (thin b) := by
  induction t generalizing s i j b with
  | zero => rfl
  | succ t ih =>
    have u := pairAt 0 c s.pc
    rw [loc,execute]
    cases e : c.get? s.pc with
    | none =>
      rw [e] at u
      have f : (emit 0 c).get? (encode s i j).pc = none := u
      rw [compute,f]
    | some a =>
      rw [e,Nat.zero_add] at u
      have x : (emit 0 c).get? (encode s i j).pc = some (first (loc s.pc) a) := u.left
      have k (h : ∀ v, a ≠ .stop v) :
          compute (emit 0 c) (loc t+1+1) (encode s i j) b =
            execute c t (nextState s (readBit (thin b) 0) a) ((thin b).drop 1) := by
        have m : ∀ v, first (loc s.pc) a ≠ .halt v := by
          intro v
          cases a <;> first | exact False.elim (h _ rfl) | intro e; cases e
        have n : ∀ v, second a ≠ .halt v := by
          intro v
          cases a <;> first | exact False.elim (h _ rfl) | intro e; cases e
        have r := jump s i j a (readBit b 0) (readBit (b.drop 1) 0) h
        have l : (emit 0 c).get? (step (encode s i j) (readBit b 0) (first (loc s.pc) a)).pc =
            some (second a) := by rw [r.left]; exact u.right
        rw [transition x m,transition l n,(thinRead b).left,(thinRead b).right]
        cases r.right with
        | intro g w => cases w with
          | intro z q => rw [q]; exact ih _ g z _
      cases a with
      | stop v =>
        rw [compute,x]
        exact congrArg (Prod.mk v) (plainRead s.left)
      | push _ _ _ => exact k (by intro v e; cases e)
      | pop _ _ _ _ => exact k (by intro v e; cases e)
      | toss _ _ => exact k (by intro v e; cases e)
#print axioms thinRead
#print axioms transition
#print axioms simulate
end SatReview.Gen.Hist.VM.TapeTM
