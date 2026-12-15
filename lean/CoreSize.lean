import SelectionRows
namespace SatReview.Gen.Hist
open Names
theorem plusRows (p : Constants) (w : Nat) (x y : Bus) (s : Bool) :
    boundedRows (plus p w x y s) (25*w) := by
  unfold plus
  apply returnRows
  apply stepRows
  intro _ _ _
  exact Nat.le_refl 25

theorem chooseRows (p : Constants) (w : Nat) (c : Wire) (x y : Bus) :
    boundedRows (choose p w c x y) (15*w) := by
  unfold choose
  apply returnRows
  apply stepRows
  intro _ _ _
  exact Nat.le_refl 15

theorem divideRows (p : Constants) (w b : Nat) (x : Bus) :
    boundedRows (divide p w b x) (40*w*w) := by
  unfold divide
  apply stepRows
  intro j a
  unfold divStep
  apply resetRows
  have e : 40*w = 25*w+15*w := Rank.addProduct 25 15 w
  rw [e]
  apply bindRows (plusRows _ _ _ _ _)
  intro _
  exact returnRows (chooseRows _ _ _ _ _)

theorem tailRows (p : Constants) (w b c : Nat) (x y : Bus) :
    boundedRows (tailSelect p w b c x y) (65*w) := by
  unfold tailSelect
  apply resetRows
  have e : 65*w = 25*w+(25*w+15*w) := by rw [← Rank.addProduct 25 15,← Rank.addProduct]
  rw [e]
  apply bindRows (plusRows _ _ _ _ _)
  intro _
  exact bindRows (plusRows _ _ _ _ _) (fun _ => chooseRows _ _ _ _ _)

theorem lookupRows (p : Constants) (r : Nat) (a : Bus) (data : List Nat) :
    boundedRows (lookup p r a data) (selectorSize r+9*r) := by
  unfold lookup after
  apply resetRows
  apply bindRows (selectionRows _ _)
  intro _
  apply returnRows
  apply stepRows
  intro _ _ _
  exact Nat.le_refl 9

def mapRows (w r : Nat) := 40*w*w + (selectorSize r+9*r+65*w)

theorem historyRows (p : Constants) (w r : Nat) (ms : List MapData) (x : Bus) :
    boundedRows (history p w r ms x) (mapRows w r*ms.length) := by
  unfold history
  apply stepRows
  intro j a
  unfold restore mapRows
  apply bindRows (divideRows _ _ _ _)
  intro _
  exact bindRows (lookupRows _ _ _ _) (fun _ => tailRows _ _ _ _ _ _)

theorem allocateRows (e : Nat) : boundedRows (allocate e) (e+2) := by
  unfold allocate
  apply resetRows
  have h : 1*e+2 = e+2 := by rw [Nat.one_mul]
  rw [← h]
  apply bindRows
  · apply stepRows
    intro _ _ _
    exact Nat.le_refl _
  · intro _ _
    exact Nat.le_refl 2

theorem checkRows (p : Constants) (x : Bus) (f : Source) :
    boundedRows (checkSource p x f) (15*f.length) := by
  unfold checkSource
  apply stepRows
  intro _ _ _
  exact Nat.le_refl 15

theorem forceRows (x : Wire) : boundedRows (force x) 2 := fun _ => Nat.le_refl 2

def frontSize (d : Input) :=
  (d.extra+2)+(2+(2+(25*d.w+(2+(mapRows d.w d.r*d.maps.length+(15*d.source.length+2))))))

theorem frontRows (d : Input) : boundedRows (front d) (frontSize d) := by
  unfold front frontSize
  apply bindRows (allocateRows _)
  intro _
  apply bindRows (forceRows _)
  intro _
  apply bindRows (forceRows _)
  intro _
  apply bindRows (plusRows _ _ _ _ _)
  intro _
  apply bindRows (forceRows _)
  intro _
  apply bindRows (historyRows _ _ _ _ _)
  intro _
  apply bindRows (checkRows _ _ _)
  intro _
  exact returnRows (forceRows _)

#print axioms plusRows
#print axioms chooseRows
#print axioms divideRows
#print axioms tailRows
#print axioms lookupRows
#print axioms historyRows
#print axioms allocateRows
#print axioms checkRows
#print axioms forceRows
#print axioms frontRows
end SatReview.Gen.Hist
