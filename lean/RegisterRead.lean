import RegisterAccess
namespace SatReview.Gen.Hist.VM
open Names
def readCode (i p e z o : Nat) : Code :=
  let q := p+width i
  let a := q+3
  let b := a+width i
  let d := b+width i
  walk false i p q ++ ([.pop false (q+1) (q+1) (q+2),.push false false a,.pop false a b d] ++
    (walk true i a e ++ (walk true i b z ++ walk true i d o)))

theorem readPath {c : Code} {p i e z o : Nat} {xs : Bank}
    (l : Loaded c p (readCode i p e z o)) (h : xs.length = i) (x : Bits) (ys : Bank) :
    Path c (base p (xs++(x::ys))) (distance xs + 2 + distance xs)
      (base (popNext x e z o) (xs++(x.drop 1::ys))) := by
  let q := p+width i
  let a := q+3
  let b := a+width i
  let d := b+width i
  have w := parts (a:=walk false i p q) l (walkSize _ _ _ _)
  have m := parts (q:=3) w.right rfl
  have v := parts m.right (walkSize _ _ _ _)
  have t := parts v.right (walkSize _ _ _ _)
  have enter := seek w.left h (x::ys)
  let tail := pack ys
  let saved := pack (save xs [])
  have tag := popHere (m.left 0 (.pop false (q+1) (q+1) (q+2)) rfl) (frame x tail) saved
  cases x with
  | nil =>
    have push := pushHere (m.left 1 (.push false false a) rfl) tail saved
    exact (enter.join (tag.join push)).join (restore v.left h ([]::ys))
  | cons bit rest =>
    have get := popHere (m.left 2 (.pop false a b d) rfl) (bit::frame rest tail) saved
    cases bit with
    | false => exact (enter.join (tag.join get)).join (restore t.left h (rest::ys))
    | true => exact (enter.join (tag.join get)).join (restore t.right h (rest::ys))

theorem writeSize (i p j : Nat) (v : Bool) :
    (writeCode i v p j).length = width i+(2+width i) := by
  unfold writeCode
  dsimp only
  rw [lenCat,lenCat,walkSize,walkSize]
  rfl

theorem readSize (i p e z o : Nat) :
    (readCode i p e z o).length = width i+(3+(width i+(width i+width i))) := by
  unfold readCode
  dsimp only
  rw [lenCat,lenCat,lenCat,lenCat,walkSize,walkSize,walkSize,walkSize]
  rfl
#print axioms readPath
#print axioms writeSize
#print axioms readSize
end SatReview.Gen.Hist.VM
