import TripletCompare
namespace SatReview.Gen.Hist.VM.Triplet
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def set (u : Bool) := Forge.fork 1 (fun f => put 1 (f && !u))
def update := Forge.fork 2 Triplet.set
def check := put 2 true ;; each 6 body ;; update
def flag (f : Bool) (t z : Nat) := if t = z then false else f
def slot (f : Bool) (x y z s : Bits) (r : Bank) :=
  []::[f]::[]::x::y::z::s::r
theorem finish (d : Nat) (f u : Bool) (s : Bits) (r : Bank) :
    Good d update (desk f u [] [] [] s r) (slot (f && !u) [] [] [] s r) := by
  let t := []::[]::[]::s::r
  have m := chooseBit [[]] [] ([]::t) f (fun v => put 1 (v && !u))
    (write d [[]] [] ([]::t) (f && !u))
  exact chooseBit [[],[f]] [] t u Triplet.set m
theorem checkOk {d k t : Nat} (a b c : Nat) (f : Bool) (s : Bits) (r : Bank)
    (l : k ≤ d) (p : t < 2^k) :
    Good d check (slot f (Direct.word k t) (Direct.word k a) (Direct.word k b)
        (frame (Direct.word k c) s) r)
      (slot (flag f t (Triplet.sum k a b c)) [] [] [] s r) := by
  cases scan d k t a b c f true s r with
  | intro u h =>
    have e : (f && !u) = flag f t (Triplet.sum k a b c) := by
      cases decEq t (Triplet.sum k a b c) with
      | isTrue w =>
        rw [flag,if_pos w,h.left.mpr ⟨rfl,(equal a b c p).mpr w⟩]
        cases f <;> rfl
      | isFalse w =>
        rw [flag,if_neg w]
        cases u with
        | false => cases f <;> rfl
        | true => exact False.elim (w ((equal a b c p).mp (h.left.mp rfl).right))
    have m := Forge.Walk.exit [[],[f],[u],[],[],[]] s r h.right l
    rw [← e]
    exact (write d [[],[f]] [] (Direct.word k t::Direct.word k a::Direct.word k b::
      frame (Direct.word k c) s::r) true).next (m.next (finish d f u s r))
#print axioms finish
#print axioms checkOk
end SatReview.Gen.Hist.VM.Triplet
