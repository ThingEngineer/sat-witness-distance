import StartPrimitive
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def Cell (r : Bank) (i : Nat) (a : Bits) :=
  ∃ x y : Bank, x.length+1=i ∧ x++(a::y)=r

theorem saveCell {r : Bank} {i d : Nat} {a : Bits} (h : Cell r i a) (g : Bits)
    (l : a.length ≤ d) : Good d (spill i 0) (g::r) (packetWord a g::r) := by
  cases h with
  | intro x h => cases h with
    | intro y e =>
      rw [← e.left,← e.right]
      exact headSave (f:=fun b => x++(b::y)) ⟨x,y,rfl,fun _ => rfl⟩ _ _ l

def simple (i : Nat) (pin positive : Bool) :=
  literal ([false,false,false,positive,true,true,true] ++
    (if pin then [true,false] else [false])) ;; spill i 0 ;; put 0 true
def pushGate (a : Gate) (g : Bits) := true::Emit.recordBits a g

theorem simpleOk {d i : Nat} {r : Bank} (x : Wire) (g : Bits) (pin : Bool)
    (h : Cell r i (digitsOf x)) (l : (digitsOf x).length ≤ d) :
    Good d (simple i pin x.pos) (g::r)
      (pushGate (if pin then .pin x else .alloc x) g::r) := by
  let s := [false,false,false,x.pos,true,true,true] ++
    (if pin then [true,false] else [false])
  have a := literalOk d s g r
  have b := saveCell h (s++g) l
  have c := write d [] (packetWord (digitsOf x) (s++g)) r true
  cases pin <;> exact a.next (b.next c)

def pattern (f : Op2) (p q : Bool) :=
  [false,p,q,true,true,true,true,true,true,false,f true true,f true false,f false true,f false false]
def binaryOp (f : Op2) (i j : Nat) (p q : Bool) :=
  literal (pattern f p q) ;; spill 1 0 ;; spill j 0 ;; spill i 0 ;; put 0 true

theorem binaryOk {d i j : Nat} {r : Bank} (f : Op2) (x y : Wire) (k : Nat) (g : Bits)
    (a : Cell r i (digitsOf x)) (b : Cell r j (digitsOf y)) (c : Cell r 1 (valKey k))
    (u : (digitsOf x).length ≤ d) (v : (digitsOf y).length ≤ d) (w : (valKey k).length ≤ d) :
    Good d (binaryOp f i j x.pos y.pos) (g::r) (pushGate (.logic f x y k) g::r) := by
  let s := pattern f x.pos y.pos ++ g
  let t := packetWord (valKey k) s
  let z := packetWord (digitsOf y) t
  exact (literalOk d (pattern f x.pos y.pos) g r).next ((saveCell c s w).next
    ((saveCell b t v).next ((saveCell a z u).next (write d [] (packetWord (digitsOf x) z) r true))))
#print axioms saveCell
#print axioms simpleOk
#print axioms binaryOk
end SatReview.Gen.Hist.VM.Start
