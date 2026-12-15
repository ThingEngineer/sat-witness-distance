import ResizeWord
namespace SatReview.Gen.Hist.VM.Resize
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def send := Forge.fork 1 (fun v => Forge.put 2 v)
def before (x y : Bits) := [[],x,y,[],[],[],[]]
def desk (x y : Bits) (j : Nat) (r : Bank) := Resize.before x y ++ (unary j []::r)
theorem one (d : Nat) (x y : Bits) (r : Bank) :
    Good d Resize.send ([]::x::y::r) ([]::x.drop 1::(readBit x 0::y)::r) := by
  cases x with
  | nil =>
    exact Start.chooseEmpty [[]] (y::r) (fun v => Forge.put 2 v) (Forge.write d [[],[]] y r false)
  | cons v x =>
    exact chooseBit [[]] x (y::r) v (fun w => Forge.put 2 w) (Forge.write d [[],x] y r v)

theorem scan (d j : Nat) (x y : Bits) (r : Bank) :
    Laps d 7 Resize.send j (desk x y j r)
      (Resize.before (x.drop j) (rev (Resize.fit j x) y) ++ ([]::r)) := by
  induction j generalizing x y with
  | zero => exact Forge.done d _ (Resize.before x y) [] r
  | succ j ih =>
    have a := Resize.one d x y ([]::[]::[]::[]::unary j []::r)
    have p : (x.drop 1).drop j = x.drop (j+1) := by
      cases x with
      | nil => cases j <;> rfl
      | cons _ _ => rfl
    have w := ih (x.drop 1) (readBit x 0::y)
    rw [p] at w
    exact Forge.lap (Resize.before x y) (unary j []) r a w
#print axioms one
#print axioms scan
end SatReview.Gen.Hist.VM.Resize
