import GroveNode
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def emitCouple (s p q : Bool) :=
  maj p q ;; (if s then raw (!p) (!q) false ;; raw p q true else pass)

theorem coupleOk {d i : Nat} (s : Bool) (x y : Aux) (g : Bits) (r : Bank)
    (hx : (keyA x).length ≤ d) (hy : (keyA y).length ≤ d) (hi : K i ≤ d) :
    Good d (emitCouple s x.pos y.pos) (node g i x y r)
      (node (tape (coupleLog s x y i).gates g) i x y r) := by
  have a := majOk x y g r hx hy hi
  cases s
  · exact a.next (idle _ _)
  · let t := pushGate (.maj x y root i false) g
    have u := rawOk i (Gen.inv x) (Gen.inv y) false t r hx hy
    have v := rawOk i x y true (pushGate (.raw (Gen.inv x) (Gen.inv y) (Gen.inv root)) t) r hx hy
    exact a.next (u.next v)

theorem nodeShape (s : Bool) (x y : Aux) (i : Nat) :
    (couple s x y i).value = aux i ∧ (couple s x y i).next = i+1 := by
  cases s <;> exact ⟨rfl,rfl⟩
#print axioms coupleOk
#print axioms nodeShape
end SatReview.Gen.Hist.VM.Grove
