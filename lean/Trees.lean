import Words
namespace SatReview.Gen

abbrev Signals := List Aux
variable {α β : Type}
def eachA (f : α → Build β 0) : List α → Build (List β) 0
  | [] => done []
  | x :: xs => seqB (f x) fun y => seqB (eachA f xs) fun ys => done (y :: ys)
def forA (xs : List α) (f : α → Build Unit 0) : Build Unit 0 :=
  seqB (eachA f xs) fun _ => done ()

def majPair (x y z : Aux) : Build Unit 0 :=
  seqB (emitA (inv x) (inv y) z) fun _ => emitA x y (inv z)

def majority (x y z : Aux) (terminal : Bool := false) : Build Aux 0 :=
  let alloc : Build Aux 0 := if terminal then fun i => ⟨aux i,i+1,[],Nat.le_refl 0⟩ else special
  seqB alloc fun out =>
  seqB (majPair x y out) fun _ =>
  seqB (majPair x z out) fun _ =>
  seqB (majPair y z out) fun _ => done out

def couple (sel : Bool) (x y : Aux) : Build Aux 0 :=
  seqB (majority x y root) fun z =>
  if sel then
    seqB (emitA (inv x) (inv y) (inv root)) fun _ =>
    seqB (emitA x y root) fun _ => done z
  else done z

def level (sel : Bool) : Signals → Build Signals 0
  | [] => done []
  | [x] => done [x]
  | x :: y :: xs => seqB (couple sel x y) fun z =>
    seqB (level sel xs) fun zs => done (z :: zs)

def tree (r : Nat) (sel : Bool) (leaves : Signals) : Build Aux 0 :=
  seqB (resetCost (steps (k:=0) (fun _ => level sel) leaves r) (Nat.zero_mul r))
    fun xs => done (xs.getD 0 (inv root))

def column (r : Nat) (leaves : Signals) (digits : Nat → Nat) (j : Nat) : Build Aux 0 :=
  tree r false (leaves.enum.map fun ix => if digit (digits ix.fst) j then ix.snd else inv root)

def selection (r : Nat) (data : List Nat) : Build (Signals × Signals) 0 :=
  seqB (eachA (fun _ => special) (List.range (2^r))) fun leaves =>
  seqB (tree r true leaves) fun u =>
  seqB (emitA (inv u) root root) fun _ =>
  seqB (emitA u (inv root) (inv root)) fun _ =>
  seqB (eachA (column r leaves (fun j => j)) (List.range r)) fun ins =>
  seqB (eachA (column r leaves (fun j => data.getD j 0)) (List.range r)) fun outs =>
  done (ins,outs)

def lookup (p : Constants) (r : Nat) (addr : Bus) (data : List Nat) : Build Bus (20*r) :=
  after (selection r data) fun io =>
  seqB (steps (fun j (acc : Bus) =>
      seqB (link (addr.getD j p.zero) (io.fst.getD j root)) fun _ =>
      seqB (dataBit (io.snd.getD j root)) fun b => done (b :: acc)) [] r)
    fun rev => done rev.reverse

structure MapData where
  q : Nat
  kept : List Nat

def mapPrice (w r : Nat) := 224*w*w + (20*r + 364*w)
def restore (p : Constants) (w r : Nat) (m : MapData) (x : Bus) :
    Build Bus (mapPrice w r) :=
  let b := m.kept.length
  seqB (divide p w b x) fun qr =>
  seqB (lookup p r qr.snd m.kept) fun low =>
  tailSelect p w (m.q*b) (m.q*2^r) x (low ++ qr.fst.take (w-r))

-- Newest map first, as in the paper.
def history (p : Constants) (w r : Nat) (ms : List MapData) (x : Bus) :
    Build Bus (mapPrice w r * ms.length) :=
  steps (fun j => restore p w r (ms.getD j ⟨0,[]⟩)) x ms.length

theorem noOrdinary {α : Type} (b : Build α 0) (i : Nat) :
    cost (b i).rows = 0 := Nat.eq_zero_of_le_zero (b i).checked

theorem treeFree (r i : Nat) (data : List Nat) :
    cost (selection r data i).rows = 0 := noOrdinary (selection r data) i

theorem portsBound (p : Constants) (r i : Nat) (a : Bus) (data : List Nat) :
    cost (lookup p r a data i).rows ≤ 20*r := (lookup p r a data i).checked

#print axioms noOrdinary
#print axioms treeFree
#print axioms portsBound
end SatReview.Gen

