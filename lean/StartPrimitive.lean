import StartBoundary
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
-- Register zero inside the four-cell Forge arena is the growing gate tape.
def literal : Bits → Forge.Block
  | [] => pass
  | b::bs => literal bs ;; put 0 b

theorem literalOk (d : Nat) (bs g : Bits) (r : Bank) :
    Good d (literal bs) (g::r) ((bs++g)::r) := by
  induction bs with
  | nil => exact idle _ _
  | cons b bs ih => exact ih.next (write d [] _ r b)

def twin (a b : Nat) := spill a 0 ;; fetch 0 b

theorem twinOk {d i j : Nat} {F : Bits → Bits → Bank} (h : PairAt i j F)
    (a g : Bits) (l : a.length ≤ d) :
    Good d (twin (i+1) (j+1)) (g::F a []) (g::F a a) := by
  have t : PairAt (i+1) 0 (fun u v => v :: F u []) :=
    ⟨fun v => shifted (h.left []) [v],fun u => ⟨[],F u [],rfl,fun _ => rfl⟩⟩
  have w : PairAt 0 (j+1) (fun u v => u :: F a v) :=
    ⟨fun v => ⟨[],F a v,rfl,fun _ => rfl⟩,fun u => shifted (h.right a) [u]⟩
  exact (saveAt t a g l).next (fetchAt w a g l)

theorem headSave {d i : Nat} {f : Bits → Bank} (h : Port i f)
    (a g : Bits) (l : a.length ≤ d) :
    Good d (spill (i+1) 0) (g::f a) (packetWord a g::f a) :=
  saveAt (F:=fun u v => v::f u)
    ⟨fun v => shifted h [v],fun u => ⟨[],f u,rfl,fun _ => rfl⟩⟩ a g l

def K (i : Nat) := 2*i+1
def valKey (i : Nat) := Forge.binary (K i)
def advance (i : Nat) := increment i ;; increment i
theorem nextKey (i : Nat) : K (i+1) = K i+2 := by
  rw [K,K,Nat.mul_succ]

theorem advanceOk {d i : Nat} (h : K (i+1) ≤ d) (w r : Bank) :
    Good d (advance w.length) (w++(valKey i::r)) (w++(valKey (i+1)::r)) := by
  rw [valKey,valKey,nextKey]
  rw [nextKey] at h
  exact (incrementOk (Nat.le_of_succ_le (Nat.le_of_succ_le h)) w r).next
    (incrementOk (Nat.le_of_succ_le h) w r)
#print axioms literalOk
#print axioms twinOk
#print axioms headSave
#print axioms nextKey
#print axioms advanceOk
end SatReview.Gen.Hist.VM.Start
