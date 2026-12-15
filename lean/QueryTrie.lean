import QueryKey
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
inductive Trie (n : Nat) where
  | empty
  | node (here : CNF n) (lo hi : Trie n)

variable {n : Nat}
def here : Trie n → CNF n
  | .empty => []
  | .node c _ _ => c
def sub : Trie n → Bool → Trie n
  | .empty,_ => .empty
  | .node _ a b,v => if v then b else a
def bucket : Bits → Trie n → CNF n
  | [],t => here t
  | v::p,t => bucket p (sub t v)

def insert (c : Clause n) : Bits → Trie n → Trie n
  | [],t => .node (c::here t) (sub t false) (sub t true)
  | false::p,t => .node (here t) (insert c p (sub t false)) (sub t true)
  | true::p,t => .node (here t) (sub t false) (insert c p (sub t true))

theorem atKey (c : Clause n) (p : Bits) (t : Trie n) :
    bucket p (insert c p t) = c::bucket p t := by
  induction p generalizing t with
  | nil => rfl
  | cons v p ih => cases v <;> exact ih _

theorem offKey (c : Clause n) (p b : Bits) (t : Trie n) (h : b ≠ p) :
    bucket b (insert c p t) = bucket b t := by
  induction p generalizing b t with
  | nil =>
    cases b with
    | nil => exact False.elim (h rfl)
    | cons v b => cases v <;> rfl
  | cons v p ih =>
    cases b with
    | nil => cases v <;> rfl
    | cons w b =>
      cases v <;> cases w
      · exact ih b _ (fun e => h (congrArg (List.cons false) e))
      · rfl
      · rfl
      · exact ih b _ (fun e => h (congrArg (List.cons true) e))

theorem vacant (p : Bits) : bucket p (.empty : Trie n) = [] := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih
#print axioms atKey
#print axioms offKey
#print axioms vacant
end SatReview.Gen.Hist.VM.Query
