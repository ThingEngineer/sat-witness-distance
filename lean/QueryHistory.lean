import QueryNumbers
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def historyBits (v : HistoryState) := putNumber v.snd (putList putMap v.fst [])

def decodeHistory (b : Bits) : Option HistoryState :=
  let u := numberAt b
  match scanList getMap u.snd.length u.snd with
  | some (ms,[]) =>
    let v := (ms,u.fst)
    if historyBits v = b then some v else none
  | _ => none

theorem mapMonotone (u : MapData) (z : Bits) : z.length ≤ (putMap u z).length :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (listMinimum putNumber numberMonotone u.kept z))
    (numberMonotone _ _)

theorem roundtrip (v : HistoryState) : decodeHistory (historyBits v) = some v := by
  have l := listMinimum putMap mapMonotone v.fst []
  have a := Nat.le_trans (Nat.le_trans (Nat.le_succ v.fst.length) (Nat.le_add_right _ _)) l
  have e := scanListPut getMap putMap v.fst _ [] a (fun x _ => mapRead x)
  rw [decodeHistory,historyBits,numberRead]
  dsimp only
  rw [e]
  dsimp only
  exact if_pos rfl

theorem historyInject {v w : HistoryState} (h : historyBits v = historyBits w) : v = w := by
  have a := congrArg decodeHistory h
  rw [roundtrip,roundtrip] at a
  exact Option.some.inj a
#print axioms mapMonotone
#print axioms roundtrip
#print axioms historyInject
end SatReview.Gen.Hist.VM.Query
