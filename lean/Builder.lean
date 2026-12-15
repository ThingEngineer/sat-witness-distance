import Split
import Ranks

namespace SatReview.Gen

-- Fresh names share one counter, starting at 1. Name 0 is the anchor.
-- A signal's sign is its polarity in a logical clause.
structure Wire where
  id : Nat
  plain : Bool
  pos : Bool
  deriving Repr
def neg (x : Wire) : Wire := {x with pos := !x.pos}
def plain (i : Nat) : Wire := ⟨i,true,true⟩
structure Aux where
  id : Nat
  pos : Bool
  deriving Repr
def aux (i : Nat) : Aux := ⟨i,true⟩
def inv (x : Aux) : Aux := ⟨x.id,!x.pos⟩
def liftA (x : Aux) : Wire := ⟨x.id,false,x.pos⟩
def root := aux 0
def R := liftA root

structure Row where
  x : Wire
  y : Wire
  z : Wire
  deriving Repr
abbrev Rows := List Row
def fee (x : Wire) := 2 * bit x.plain
def cost : Rows → Nat
  | [] => 0
  | c :: cs => (fee c.x + fee c.y + fee c.z) + cost cs

theorem costJoin (p q : Rows) : cost (p ++ q) = cost p + cost q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih => rw [List.cons_append,cost,cost,ih,← Nat.add_assoc _ (cost cs) (cost q)]

-- A budget always describes actual emitted rows. The next fresh name
-- is passed to the continuation, never taken from an input value.
structure Batch (α : Type) (k : Nat) where
  value : α
  next : Nat
  rows : Rows
  checked : cost rows ≤ k

abbrev Build (α : Type) (k : Nat) := Nat → Batch α k
variable {α β : Type} {k l : Nat}
def done (x : α) : Build α 0 := fun i => ⟨x,i,[],Nat.le_refl 0⟩
def seqB (a : Build α k) (b : α → Build β l) : Build β (k+l) := fun i =>
  let p := a i
  let q := b p.value p.next
  ⟨q.value,q.next,p.rows ++ q.rows,by
    rw [costJoin]
    exact Nat.add_le_add p.checked q.checked⟩
def resetCost (b : Build α k) (e : k = l) : Build α l := fun i =>
  let p := b i
  ⟨p.value,p.next,p.rows,Eq.mp (congrArg (fun j => cost p.rows ≤ j) e) p.checked⟩

def after (x : Build α 0) (y : α → Build β k) : Build β k :=
  resetCost (seqB x y) (Nat.zero_add k)

def steps (step : Nat → α → Build α k) (base : α) : (n : Nat) → Build α (k*n)
  | 0 => done base
  | n+1 => seqB (steps step base n) (step n)

def label : Build Wire 4 := fun i =>
  let x := plain i
  ⟨x,i+1,[⟨x,neg x,R⟩],Nat.le_refl 4⟩
def special : Build Aux 0 := fun i =>
  let x := liftA (aux i)
  ⟨aux i,i+1,[⟨x,neg x,R⟩],Nat.le_refl 0⟩
def emitA (x y z : Aux) : Build Unit 0 := fun i =>
  ⟨(),i,[⟨liftA x,liftA y,liftA z⟩],Nat.le_refl 0⟩

def flipIf (w : Wire) (b : Bool) := if b then neg w else w
abbrev Op2 := Bool → Bool → Bool
def forbidden (f : Op2) (x y z : Wire) (a b : Bool) : Row :=
  ⟨flipIf x a,flipIf y b,flipIf z (!(f a b))⟩
def table (f : Op2) (x y z : Wire) : Rows :=
  [forbidden f x y z false false, forbidden f x y z false true,
   forbidden f x y z true false, forbidden f x y z true true]

theorem flipFee (x : Wire) (b : Bool) : fee (flipIf x b) = fee x := by
  cases b <;> rfl

theorem tableCost (f : Op2) (x y z : Wire) : cost (table f x y z) =
    8 * (bit x.plain + bit y.plain + bit z.plain) := by
  unfold table forbidden
  repeat rw [cost]
  repeat rw [flipFee]
  unfold fee
  cases x.plain <;> cases y.plain <;> cases z.plain <;> rfl

def binary (f : Op2) (x y : Wire) : Build Wire 28 :=
  seqB (l:=24) label fun z => fun i => ⟨z,i,table f x y z,by
    rw [tableCost]
    cases x.plain <;> cases y.plain <;> cases z.plain <;> decide⟩

def force (x : Wire) : Build Unit 8 := fun i =>
  ⟨(),i,[⟨x,x,R⟩,⟨x,x,neg R⟩],by
    repeat rw [cost]
    unfold fee
    cases x.plain
    · exact Nat.zero_le _
    · exact Nat.le_refl 8⟩

def link (x : Wire) (z : Aux) : Build Unit 8 := fun i =>
  ⟨(),i,table (fun a b => !xor2 a b) R x (liftA z),by
    rw [tableCost]
    cases x.plain
    · exact Nat.zero_le _
    · exact Nat.le_refl 8⟩

def convert (x : Wire) : Build Aux 8 :=
  after special fun z => seqB (link x z) fun _ => done z

def dataBit (z : Aux) : Build Wire 12 :=
  seqB label fun x => seqB (link x z) fun _ => done x

#print axioms costJoin
#print axioms flipFee
#print axioms tableCost
end SatReview.Gen

