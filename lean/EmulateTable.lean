import EmulateInspect
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def address (c : TapeTM.Table) (p fault i : Nat) :=
  match c.get? i with
  | none => fault
  | some _ => p+33*i
def dispatch (p : Nat) (a : Nat → Nat) (out : Ports) : Cmd → Ins
  | .inspect _ _ _ _ => .take 0 out.fault (p+1) (p+1)
  | .toss z o => .take 0 out.fault (a z) (a o)
  | .halt v => .take 0 out.fault (out.exit v) (out.exit v)
def payload (p : Nat) (a : Nat → Nat) : Cmd → Listing
  | .inspect d e z o =>
    inspect p (if d then 3 else 1) (if d then 4 else 2) a e z o
  | _ => List.replicate 32 (.halt false)
def table (a : Nat → Nat) (out : Ports) : Nat → TapeTM.Table → Listing
  | _,[] => []
  | p,c::cs => [Emulate.dispatch p a out c] ++
    (payload (p+1) a c ++ Emulate.table a out (p+33) cs)

theorem payloadSize (p : Nat) (a : Nat → Nat) (c : Cmd) : (payload p a c).length = 32 := by
  cases c with
  | inspect _ _ _ _ => exact inspectSize _ _ _ _ _ _ _
  | toss _ _ => rfl
  | halt _ => rfl

theorem tableSize (a : Nat → Nat) (out : Ports) (p : Nat) (c : TapeTM.Table) :
    (Emulate.table a out p c).length = 33*c.length := by
  induction c generalizing p with
  | nil => rfl
  | cons c cs ih =>
    rw [Emulate.table,lenCat,lenCat,payloadSize,ih,List.length_cons c cs,Nat.mul_succ,
      ← Nat.add_assoc,Nat.add_comm _ 33]
    rfl

theorem locate {a : Nat → Nat} {out : Ports} {P : Listing} {p i : Nat} {c : TapeTM.Table} {u : Cmd}
    (l : Placed P p (Emulate.table a out p c)) (e : c.get? i = some u) :
    At P (p+33*i) (Emulate.dispatch (p+33*i) a out u) ∧
    Placed P (p+33*i+1) (payload (p+33*i+1) a u) := by
  induction c generalizing i p with
  | nil => cases i <;> cases e
  | cons v c ih =>
    have h := placedParts (placedParts l).right
    cases i with
    | zero =>
      have k : some v = some u := e
      cases k
      exact ⟨l 0 _ rfl,h.left⟩
    | succ i =>
      have t := h.right
      rw [payloadSize] at t
      rw [Nat.mul_succ,Nat.add_comm (33*i),← Nat.add_assoc]
      exact ih (i:=i) (p:=p+33) t e
#print axioms payloadSize
#print axioms tableSize
#print axioms locate
end SatReview.Gen.Hist.VM.Emulate
