import ResolveSeek
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def wrap (x : Wire) := x.pos::digitsOf x
def assign (x : Wire) (b : Bool) := flipIf x (!b)
theorem signedKey {x : Wire} (h : x.pos = true) (b : Bool) :
    wrap (assign x b) = b::digitsOf x := by
  cases x with
  | mk i t v =>
    cases v
    · cases h
    · cases b <;> rfl

def signCode (b : Bool) := put 6 b
def readCode := Prime ;; takeKey ;; Forge.fork 8 signCode
variable {n d : Nat}
def atWire (xs : Bus) (zero : Wire) (l : Lit n) :=
  assign (xs.getD l.idx.val zero) l.sign

structure Room (d n : Nat) (xs : Bus) : Prop where
  wide : n ≤ xs.length
  time : n ≤ d
  word : (Splice.buf xs).length+1 ≤ d
  positive : Rebuild.positiveBus xs

theorem readOk {xs : Bus} (h : Room d n xs) (g i c z u : Bits)
    (zero : Wire) (l : Lit n) (s : Bits) (r : Bank) (b : u.length ≤ d) :
    Good d readCode (buffer g i c z (Splice.buf xs) [] u ++ (putLit l s::r))
      (buffer g i c z (Splice.buf xs) [] (wrap (atWire xs zero l)) ++ (s::r)) := by
  let w := Splice.buf xs
  let x := xs.getD l.idx.val zero
  have v := Nat.lt_of_lt_of_le l.idx.isLt h.wide
  have p := h.positive x (nextFrame xs _ zero v).right
  have t := Nat.le_of_succ_le h.word
  have a := PrimeOk g i c z w u (putLit l s) r b t
  have k := getOk g i c z xs l.idx.val zero (l.sign::s) r t v
    (Nat.le_trans (Nat.le_of_lt l.idx.isLt) h.time)
  rw [atWire,signedKey p]
  exact a.next (k.next (chooseBit (buffer g i c z w [] (digitsOf x)) s r l.sign signCode
    (write d [g,i,c,z,w,[]] (digitsOf x) ([]::s::r) l.sign)))
#print axioms signedKey
#print axioms readOk
end SatReview.Gen.Hist.VM.Resolve
