import ResolveSign
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def branch (b : Bool) := if b then readCode else put 8 false
def next := Forge.fork 8 branch

variable {d n : Nat} {xs : Bus}
def resolve (xs : Bus) (z prev : Wire) (cl : Clause n) :=
  (cl.map (atWire xs z)).getD 0 prev
def short (d : Nat) (x : Wire) := (wrap x).length ≤ d

theorem sizeOk (h : Room d n xs) (z : Wire) (l : Lit n) :
    short d (atWire xs z l) := by
  have v := Nat.lt_of_lt_of_le l.idx.isLt h.wide
  have p := (nextFrame xs _ z v).right
  rw [short,atWire,signedKey (h.positive _ p)]
  exact Nat.le_trans (Nat.succ_le_succ (Divider.keyFits _ _ p)) h.word

theorem nextOk (h : Room d n xs) (g i c : Bits)
    (z prev : Wire) (cl : Clause n) (s : Bits) (r : Bank) (b : short d prev) :
    Good d next
      (buffer g i c (digitsOf z) (Splice.buf xs) [] (wrap prev) ++ (putList putLit cl s::r))
      (buffer g i c (digitsOf z) (Splice.buf xs) [] (wrap (resolve xs z prev cl)) ++
        (putList putLit (cl.drop 1) s::r)) := by
  let a := buffer g i c (digitsOf z) (Splice.buf xs) [] (wrap prev)
  cases cl with
  | nil => exact chooseBit a s r false branch (write d a s r false)
  | cons l ls =>
    exact chooseBit a (putLit l (putList putLit ls s)) r true branch
      (readOk h g i c (digitsOf z) (wrap prev) z l (putList putLit ls s) r b)

theorem nextSize (h : Room d n xs) (z prev : Wire) (cl : Clause n) (b : short d prev) :
    short d (resolve xs z prev cl) := by
  cases cl with
  | nil => exact b
  | cons l _ => exact sizeOk h z l
#print axioms sizeOk
#print axioms nextOk
#print axioms nextSize
end SatReview.Gen.Hist.VM.Resolve
