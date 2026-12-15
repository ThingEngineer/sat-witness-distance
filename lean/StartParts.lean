import StartDevice
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def tested (d : Input) := Emit.expand (initialPart d.extra d.limit)
def compareLog (d : Input) :=
  plusLog (constants d.extra) d.w (extended d.extra)
    (number (constants d.extra) d.w d.limit) true (Hist.beginAt d)

theorem comparatorNames (d : Input) :
    (cmp d).next = lengthID d.extra ∧
    (cmp d).value.snd = carryAt d.extra (widthOf d.extra) ∧
    (compareLog d).gates = adder d.extra d.limit (widthOf d.extra) := by
  have c : constants d.extra = consts d.extra := constantsAt _
  rw [cmp,compareLog,Hist.beginAt,allocated,c]
  have h := nextInfo d.extra d.limit (widthOf d.extra)
  exact ⟨h.left,h.right,comparatorTrace _ _⟩

theorem pieces (d : Input) :
    let p := constants d.extra
    initialPart d.extra d.limit = (allocLog d.extra 1).gates ++
      (Gate.pin (neg p.zero) :: Gate.pin p.one :: ((compareLog d).gates ++
        [Gate.pin (neg (cmp d).value.snd)])) := by
  have h := comparatorNames d
  dsimp only
  rw [h.right.right,h.right.left,allocTrace,constantsAt,initialPart]
  repeat rw [catLaw]
  rfl

theorem testRows (d : Input) :
    let p := constants d.extra
    let i := Hist.beginAt d
    let c := cmp d
    tested d = (allocate d.extra 1).rows ++
      ((force (neg p.zero) i).rows ++ ((force p.one i).rows ++
        (c.rows ++ (force (neg c.value.snd) c.next).rows))) := by
  have h : Emit.expand (compareLog d).gates = (cmp d).rows := (compareLog d).agrees
  rw [tested,pieces,expandJoin,(allocLog d.extra 1).agrees,Emit.expand,Emit.expand,expandJoin,h]
  rfl
#print axioms comparatorNames
#print axioms pieces
#print axioms testRows
end SatReview.Gen.Hist.VM.Start
