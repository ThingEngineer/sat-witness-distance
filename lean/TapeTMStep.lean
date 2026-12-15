import TapeTMCode
namespace SatReview.Gen.Hist.VM.TapeTM
open Names Iso Aff
def blanks : Nat → Cells
  | 0 => []
  | n+1 => none :: blanks n
def store (i : Nat) (x : Bits) : Tape := ⟨blanks i,x.map some⟩
def encode (s : State) (i j : Nat) : Snapshot :=
  ⟨loc s.pc,store i s.left,store j s.right⟩

theorem uniformStep (d : Bool) (u : Action) (s : Snapshot) (b : Bool) :
    step s b (uniform d u) = act d s u := by
  have eq (c : Symbol) : select u u u c = u := by
    cases c with
    | none => rfl
    | some v => cases v <;> rfl
  exact congrArg (act d s) (eq (scan (if d then s.b else s.a).here))

theorem jump (s : State) (i j : Nat) (a : Op) (v b : Bool)
    (h : ∀ z, a ≠ .stop z) :
    let q := step (encode s i j) v (first (loc s.pc) a)
    q.pc = loc s.pc+1 ∧ ∃ k l, step q b (second a) = encode (nextState s b a) k l := by
  cases s with
  | mk pc x y =>
    cases a with
    | stop z => exact False.elim (h z rfl)
    | push d w n =>
      dsimp only [first,second]
      rw [uniformStep,uniformStep]
      cases d with
      | false =>
        cases i with
        | zero => exact ⟨rfl,0,j,rfl⟩
        | succ i => exact ⟨rfl,i,j,rfl⟩
      | true =>
        cases j with
        | zero => exact ⟨rfl,i,0,rfl⟩
        | succ j => exact ⟨rfl,i,j,rfl⟩
    | pop d e z o =>
      cases v <;> cases d
      all_goals
        first
        | refine ⟨rfl,i+1,j,?_⟩; cases x with
          | nil => rfl
          | cons w x => cases w <;> rfl
        | refine ⟨rfl,i,j+1,?_⟩; cases y with
          | nil => rfl
          | cons w y => cases w <;> rfl
    | toss z o => cases v <;> cases b <;> exact ⟨rfl,i,j,rfl⟩
#print axioms uniformStep
#print axioms jump
end SatReview.Gen.Hist.VM.TapeTM
