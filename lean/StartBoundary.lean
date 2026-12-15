import StartAdder
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
-- These later gates are a specification of the continuation, never an input.
def later (x : Input) (p : Constants) (i : Nat) : Gates :=
  let e := x.extra
  let a := Gen.history p x.w x.r x.maps (extended e) i
  let b := checkSource p a.value x.source a.next
  (historyLog p x.w x.r x.maps (extended e) i).gates ++
    ((checkLog p a.value x.source a.next).gates ++
      (Gate.pin b.value :: (scoringLog (rankBus e) x.r x.axes b.next).gates))

def beforeLater (x : Input) (p : Constants) (i : Nat) : Gates :=
  let ys := number p x.w x.limit
  let a := plus p x.w (extended x.extra) ys true i
  Gate.pin (neg p.zero) :: Gate.pin p.one ::
    ((plusLog p x.w (extended x.extra) ys true i).gates ++
     (Gate.pin (neg a.value.snd) :: later x p a.next))

theorem rawSplit (x : Input) : gatesFor x = (allocLog x.extra 1).gates ++
    beforeLater x (constants x.extra) (allocate x.extra 1).next := rfl

theorem compareSplit (x : Input) :
    let e := x.extra
    beforeLater x (consts e) (e+3) = Gate.pin (neg (plain (e+1))) :: Gate.pin (plain (e+2)) ::
      (adder e x.limit (widthOf e) ++ (closing e :: later x (consts e) (lengthID e))) := by
  let e := x.extra
  let j := widthOf e
  let a := partialSum e x.limit j
  have h : beforeLater x (consts e) (e+3) =
      Gate.pin (neg (plain (e+1))) :: Gate.pin (plain (e+2)) ::
      (comparatorLog e x.limit ++ (Gate.pin (neg a.value.snd) :: later x (consts e) a.next)) := rfl
  have z := nextInfo e x.limit j
  dsimp only
  rw [h,comparatorTrace,z.left,z.right]
  rfl

def remainder (x : Input) := later x (consts x.extra) (lengthID x.extra)

theorem splitAt (x : Input) :
    gatesFor x = initialPart x.extra x.limit ++ remainder x := by
  have c : constants x.extra = consts x.extra := constantsAt _
  rw [rawSplit,allocTrace,c,allocated,compareSplit,initialPart]
  repeat rw [catLaw]
  rfl

theorem rowPrefix (x : Input) :
    (record x).rows = Emit.expand (initialPart x.extra x.limit) ++ Emit.expand (remainder x) := by
  rw [← exactRows,splitAt,expandJoin]
#print axioms rawSplit
#print axioms compareSplit
#print axioms splitAt
#print axioms rowPrefix
end SatReview.Gen.Hist.VM.Start
