import RosterSwitch
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def firstBatch (j i : Nat) := columns (Mask.addresses j i) (List.range j) (firstKey j i)
def secondKey (j i : Nat) := (firstBatch j i).next
def secondTape (j i : Nat) (g : Bits) :=
  tape (records (Mask.addresses j i) (List.range j) (firstKey j i)).gates (firstTape j i g)
def secondBus (j i : Nat) := Grove.stream (firstBatch j i).value.reverse []

theorem switchOk {d j i : Nat} {ys : List Nat} (a : Mask.Safe (Mask.addresses j i) d)
    (b : Mask.Safe (Mask.values j i ys) d) (g : Bits) (r : Bank) :
    Good d Switch
      (resultBatch (Mask.addresses j i) (firstTape j i g) (firstKey j i) [] ++
        ([]::Mask.table ys::r))
      (startBatch (Mask.values j i ys) (secondTape j i g) (secondKey j i) (secondBus j i)
        (Mask.table ys::r)) :=
  SwitchOk (secondTape j i g) (evenKey (secondKey j i)) (Canopy.saved j i) (ticks j)
    (secondBus j i) (ticks (names j i).value.length) (Mask.table (List.range (2^j)))
    (Mask.table ys) r (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) a.height)
    a.tableSize b.tableSize

def selectCode := addressCode ;; Switch ;; Mask.batchCode

structure FitsAll (i j d : Nat) (ys : List Nat) : Prop where
  start : Canopy.Space d j i
  addr : Mask.Safe (Mask.addresses j i) d
  data : Mask.Safe (Mask.values j i ys) d
  left : K (firstKey j i + 2^j*j) ≤ d
  right : K (secondKey j i + 2^j*j) ≤ d

theorem selectionOk {d j i : Nat} {ys : List Nat} (h : FitsAll i j d ys) (g : Bits) (r : Bank) :
    Good d selectCode (Canopy.entry g i j (blank (Mask.table ys::r)))
      (resultBatch (Mask.values j i ys) (secondTape j i g) (secondKey j i) (secondBus j i) ++
        ([]::Mask.table ys::r)) :=
  (addressOk h.start h.addr h.left g (Mask.table ys::r)).next
    ((switchOk h.addr h.data g r).next
      (Mask.batchOk h.data h.right (secondTape j i g) (secondBus j i) (Mask.table ys::r)))
#print axioms switchOk
#print axioms selectionOk
end SatReview.Gen.Hist.VM.Roster
