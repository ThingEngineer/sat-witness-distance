import EmitFinal
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
-- Circuit prefix. The final forced literal requires the subtraction carry to be low.
def consts (e : Nat) : Constants := ⟨plain (e+1),plain (e+2)⟩
def widthOf (e : Nat) := e+3
def freshAt (e j : Nat) := e+3 + 5*j
def lengthID (e : Nat) := freshAt e (widthOf e)
def carryAt (e j : Nat) : Wire :=
  match j with
  | 0 => plain (e+2)
  | k+1 => plain (freshAt e k+4)

def digitWire (e v j : Nat) := constWire (consts e) v j
def rankWire (e j : Nat) := (extended e).getD j (plain (e+1))
def addGates (x y c : Wire) (i : Nat) : Gates :=
  [.logic xor2 x (neg y) i, .logic xor2 (plain i) c (i+1),
   .logic and2 x (neg y) (i+2), .logic and2 (plain i) c (i+3),
   .logic or2 (plain (i+2)) (plain (i+3)) (i+4)]
def sliceGates (e v j : Nat) :=
  addGates (rankWire e j) (digitWire e v j) (carryAt e j) (freshAt e j)
def adder : Nat → Nat → Nat → Gates
  | _,_,0 => []
  | e,v,k+1 => adder e v k ++ sliceGates e v k
def labels : Nat → Gates
  | 0 => []
  | k+1 => labels k ++ [.alloc (plain (k+1))]
def pinsAt (e : Nat) : Gates :=
  [.alloc (plain (e+1)),.alloc (plain (e+2)),.pin (neg (plain (e+1))),.pin (plain (e+2))]
def closing (e : Nat) : Gate := .pin (neg (carryAt e (widthOf e)))
def initialPart (e v : Nat) :=
  ((labels e ++ pinsAt e) ++ adder e v (widthOf e)) ++ [closing e]

theorem tickNext (e j : Nat) : freshAt e (j+1) = freshAt e j + 5 := by
  rw [freshAt,freshAt,Nat.mul_succ,← Nat.add_assoc]

theorem fullAgrees (x y c : Wire) (i : Nat) :
    (fullLog x (neg y) c i).gates = addGates x y c i := rfl

theorem tapeJoin (a b : Gates) (t : Bits) : tape (a++b) t = tape b (tape a t) := by
  induction a generalizing t with
  | nil => rfl
  | cons x a ih => rw [List.cons_append,tape,ih,tape]
#print axioms tickNext
#print axioms fullAgrees
#print axioms tapeJoin
end SatReview.Gen.Hist.VM.Start
