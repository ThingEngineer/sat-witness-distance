import ForgeStamp
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def stepLit (i : Nat) := fork i (fun v => stamp v ;; increment 1)
def triplet := stepLit 2 ;; stepLit 3 ;; stepLit 4 ;; put 9 true
def trio (i : Nat) (x y z : Bool) (t : Bits) :=
  true::packetWord (z::binary (i+2)) (packetWord (y::binary (i+1)) (packetWord (x::binary i) t))
theorem tripletOk {d : Nat} (i : Nat) (l : i+3 ≤ d)
    (a : Bits) (x y z : Bool) (u v w t : Bits) (r : Bank) :
    Good d triplet (line a (binary i) (x::u) (y::v) (z::w) t r)
      (line a (binary (i+3)) u v w (trio i x y z t) r) := by
  let p := packetWord (x::binary i) t
  let q := packetWord (y::binary (i+1)) p
  let s := packetWord (z::binary (i+2)) q
  let f := fun b => stamp b ;; increment 1
  let rest := fun b => []::[]::[]::[]::b::r
  have h1 := chooseBit [a,binary i] u ((y::v)::(z::w)::rest t) x f
    (stampOk i (Nat.le_of_succ_le (Nat.le_of_succ_le l)) x a u (y::v) (z::w) t r)
  have h2 := chooseBit [a,binary (i+1),u] v ((z::w)::rest p) y f
    (stampOk (i+1) (Nat.le_of_succ_le l) y a u v (z::w) p r)
  have h3 := chooseBit [a,binary (i+2),u,v] w (rest q) z f
    (stampOk (i+2) l z a u v w q r)
  exact h1.next (h2.next (h3.next
    (write d [a,binary (i+3),u,v,w,[],[],[],[]] s r true)))
#print axioms tripletOk
end SatReview.Gen.Hist.VM.Forge
