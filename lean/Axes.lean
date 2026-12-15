import Trees
namespace SatReview.Gen

-- A block specifies the width of the address chunk, and a sign matrix
-- by rows. True means +1. Valid instances use 2^width equal-length rows.
structure Block where
  width : Nat
  rows : List (List Bool)
abbrev Axis := List Block
abbrev Pairs := List (Axis × Axis)
def bitsUsed (axis : Axis) := axis.foldl (fun n b => n+b.width) 0

def indicator (xs : Signals) : Build Aux 0 :=
  match xs with
  | [] => done root
  | x :: ys => ys.foldl (fun (acc : Build Aux 0) y =>
      seqB acc fun z => majority z y (inv root)) (done x)

def signsFor (address : Signals) (i : Nat) : Signals :=
  address.enum.map fun jx => if digit i jx.fst then jx.snd else inv jx.snd

def writeRow (outputs : Signals) (ind : Aux) (row : List Bool) : Build Unit 0 :=
  forA outputs.enum fun jx =>
    let l := if row.getD jx.fst false then jx.snd else inv jx.snd
    seqB (emitA (inv ind) (inv root) l) fun _ => emitA ind root (inv l)

def fixedTable (address : Signals) (b : Block) : Build Signals 0 :=
  seqB (eachA (fun _ => special) (b.rows.getD 0 [])) fun out =>
  seqB (forA b.rows.enum (fun iy =>
    seqB (indicator (signsFor address iy.fst)) fun ind => writeRow out ind iy.snd))
    fun _ => done out

def timesRel (x y : Aux) : Build Aux 0 :=
  seqB (majority x y (inv root)) fun a =>
  seqB (majority x (inv y) root) fun b =>
  seqB (majority (inv x) y root) fun c =>
  majority a b c

def pairsOf (f : Aux → Aux → Build Aux 0) (xs ys : Signals) : Build Signals 0 :=
  seqB (eachA (fun x => eachA (f x) ys) xs) fun rows => done rows.join

def axisRun (address : Signals) : Axis → Build Signals 0
  | [] => done [root]
  | b :: bs =>
    seqB (fixedTable (address.take b.width) b) fun xs =>
    if bs.isEmpty then done xs else
    seqB (axisRun (address.drop b.width) bs) fun ys => pairsOf timesRel xs ys

def terminals (address : Signals) : Pairs → Build Signals 0
  | [] => done []
  | (a,b) :: rest =>
    seqB (axisRun (address.take (bitsUsed a)) a) fun xs =>
    seqB (axisRun ((address.drop (bitsUsed a)).take (bitsUsed b)) b) fun ys =>
    seqB (pairsOf (fun x y => majority x y root true) xs ys) fun here =>
    seqB (terminals (address.drop (bitsUsed a + bitsUsed b)) rest) fun there =>
    done (here ++ there)

def scoring (rank : Bus) (r : Nat) (axes : Pairs) : Build Signals (8*(r-1)) :=
  seqB (steps (fun j (acc : Signals) =>
      seqB (convert (rank.getD (j+1) R)) fun x => done (x :: acc)) [] (r-1))
    fun rev => terminals rev.reverse axes

theorem scoreFree (signals : Signals) (axes : Pairs) (i : Nat) :
    cost (terminals signals axes i).rows = 0 := noOrdinary (terminals signals axes) i

theorem terminalShape (x y : Aux) (i : Nat) :
    (majority x y root true i).rows.length = 6 ∧
    (majority x y root true i).value = aux i ∧
    (majority x y root true i).next = i+1 := ⟨rfl,rfl,rfl⟩

theorem scoreBound (rank : Bus) (r : Nat) (axes : Pairs) (i : Nat) :
    cost (scoring rank r axes i).rows ≤ 8*(r-1) := (scoring rank r axes i).checked

#print axioms scoreFree
#print axioms terminalShape
#print axioms scoreBound
end SatReview.Gen

