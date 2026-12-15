import BootPath
namespace SatReview.Gen.Hist.VM
open Names
inductive Ins where
  | put (reg : Nat) (value : Bool) (next : Nat)
  | take (reg empty zero one : Nat)
  | flip (zero one : Nat)
  | halt (answer : Bool)

abbrev Listing := List Ins

def span : Ins → Nat
  | .put i _ _ => width i+(2+width i)
  | .take i _ _ _ => width i+(3+(width i+(width i+width i)))
  | .flip _ _ => 1
  | .halt _ => 1

def expand (a : Nat → Nat) (p : Nat) : Ins → Code
  | .put i v j => writeCode i v p (a j)
  | .take i e z o => readCode i p (a e) (a z) (a o)
  | .flip z o => [.toss (a z) (a o)]
  | .halt v => [.stop v]

theorem spanExact (a : Nat → Nat) (p : Nat) (i : Ins) : (expand a p i).length = span i := by
  cases i with
  | put => exact writeSize _ _ _ _
  | take => exact readSize _ _ _ _ _
  | flip => rfl
  | halt => rfl

def offset : Listing → Nat → Nat
  | [],_ => 0
  | _::_,0 => 0
  | op::os,i+1 => span op + offset os i

def link (a : Nat → Nat) : Nat → Listing → Code
  | _,[] => []
  | p,op::os => expand a p op ++ link a (p+span op) os

def address (k : Nat) (P : Listing) (j : Nat) := 3+(k+1)+4 + offset P j
def compile (k : Nat) (P : Listing) : Code :=
  boot k ++ link (address k P) (3+(k+1)+4) P

def At (P : Listing) (i : Nat) (op : Ins) := P.get? i = some op

theorem lookupLink {c : Code} {a : Nat → Nat} {p : Nat} {P : Listing}
    (h : Loaded c p (link a p P)) {i : Nat} {op : Ins} (e : At P i op) :
    Loaded c (p+offset P i) (expand a (p+offset P i) op) := by
  induction P generalizing p i with
  | nil => cases i <;> cases e
  | cons v vs ih =>
    have t := parts (a:=expand a p v) h (spanExact _ _ _)
    cases i with
    | zero =>
      have u : some v = some op := e
      cases u
      exact t.left
    | succ i =>
      rw [offset,← Nat.add_assoc]
      exact ih t.right e

theorem linked (k : Nat) {P : Listing} {i : Nat} {op : Ins} (e : At P i op) :
    Loaded (compile k P) (address k P i) (expand (address k P) (address k P i) op) := by
  have h := parts (a:=boot k) (loaded (compile k P)) (bootSize k)
  rw [Nat.zero_add] at h
  exact lookupLink h.right e

theorem atStart (k : Nat) (P : Listing) (x : Bits) :
    Path (compile k P) ⟨0,x,[]⟩ (setup k x.length) (base (address k P 0) (x::zeros k)) := by
  have h := startPath (k:=k) (firstPart (a:=boot k) (loaded (compile k P))) x
  cases P <;> exact h
#print axioms spanExact
#print axioms lookupLink
#print axioms linked
#print axioms atStart
end SatReview.Gen.Hist.VM
