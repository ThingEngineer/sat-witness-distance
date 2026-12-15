import EmitSign
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
structure Ref where
  pin : Pin
  inv : Bool
def resolve (v : Args) (p : Ref) := flipIf (wire v p.pin) p.inv
def signCode (p : Ref) := polarity p.inv p.pin
def ownerCode (p : Ref) := owner p.pin

theorem signRef (d : Nat) (v : Args) (p : Ref) (g s o : Bits) (r : Bank) :
    Good d (signCode p) (work v g s o r) (work v g ((resolve v p).pos::s) o r) := by
  have e : (resolve v p).pos = invert (wire v p.pin).pos p.inv := by
    unfold resolve
    cases p.inv <;> rfl
  rw [e]
  exact signOk _ _ _ _ _ _ _ _

theorem ownerRef {d : Nat} (v : Args) (h : Fits v d) (p : Ref) (g s o : Bits) (r : Bank) :
    Good d (ownerCode p) (work v g s o r) (work v g s (stampOwner (resolve v p) o) r) := by
  rw [stampOwner,resolve,sameKey]
  exact ownerOk _ h _ _ _ _ _

structure Line where
  x : Ref
  y : Ref
  z : Ref
def rowAt (v : Args) (w : Line) : Row := ⟨resolve v w.x,resolve v w.y,resolve v w.z⟩
def copyLine (w : Line) := ownerCode w.z ;; ownerCode w.y ;; ownerCode w.x
def ownerTriple (a : Row) (o : Bits) := stampOwner a.x (stampOwner a.y (stampOwner a.z o))

theorem copyOk {d : Nat} (v : Args) (h : Fits v d) (w : Line) (g s o : Bits) (r : Bank) :
    Good d (copyLine w) (work v g s o r)
      (work v g s (ownerTriple (rowAt v w) o) r) :=
  (ownerRef v h w.z g s o r).next
    ((ownerRef v h w.y g s _ r).next (ownerRef v h w.x g s _ r))
#print axioms signRef
#print axioms ownerRef
#print axioms copyOk
end SatReview.Gen.Hist.VM.Emit
