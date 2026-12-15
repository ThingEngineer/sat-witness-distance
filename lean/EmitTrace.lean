import EmitGates
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
structure TraceOf (rs : Rows) where
  gates : Gates
  agrees : expand gates = rs

def single (g : Gate) : TraceOf (rows g) := ⟨[g],by
  have u (rs : Rows) : rs ++ [] = rs := by
    induction rs with
    | nil => rfl
    | cons a _ ih => exact congrArg (List.cons a) ih
  exact u (rows g)⟩

def appendTrace {rs ts : Rows} (p : TraceOf rs) (q : TraceOf ts) : TraceOf (rs++ts) :=
  ⟨p.gates++q.gates,by rw [expandJoin,p.agrees,q.agrees]⟩

variable {α β : Type} {k l : Nat}
def Logged (p : Build α k) := ∀ i, TraceOf (p i).rows
def unitLog (x : α) : Logged (Gen.done x) := fun _ => ⟨[],rfl⟩
def seqLog {p : Build α k} {q : α → Build β l}
    (u : Logged p) (v : ∀ x, Logged (q x)) : Logged (seqB p q) :=
  fun i => appendTrace (u i) (v (p i).value (p i).next)

def resetLog {p : Build α k} {e : k = l}
    (u : Logged p) : Logged (resetCost p e) := u

def stepsLog {p : Nat → α → Build α k} {x : α}
    (u : ∀ j a, Logged (p j a)) : ∀ n, Logged (steps p x n)
  | 0 => unitLog _
  | n+1 => seqLog (stepsLog u n) (u n)

def stepLog {p : Nat → α → Build α k} {x : α} {n : Nat}
    (u : ∀ j a, Logged (p j a)) : Logged (steps p x n) := stepsLog u n

def eachLog {p : α → Build β 0} (u : ∀ a, Logged (p a)) : ∀ xs, Logged (eachA p xs)
  | [] => unitLog _
  | x::xs => seqLog (u x) (fun _ => seqLog (eachLog u xs) (fun _ => unitLog _))

def forLog {p : α → Build Unit 0} {xs : List α} (u : ∀ a, Logged (p a)) :
    Logged (forA xs p) := seqLog (eachLog u xs) (fun _ => unitLog _)

theorem singleCount (g : Gate) : (single g).gates.length = 1 := rfl
theorem mergeLog {rs ts : Rows} (p : TraceOf rs) (q : TraceOf ts) :
    (appendTrace p q).gates = p.gates ++ q.gates := rfl
#print axioms singleCount
#print axioms mergeLog
end SatReview.Gen.Hist.VM.Emit
