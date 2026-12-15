import RosterPrefix
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def tableCode := Clone ;; rangeCode
def startBatch (a : Mask.Data) (g : Bits) (i : Nat) (v : Bits) (r : Bank) :=
  Mask.phase a g i 0 v ++ (ticks a.r::r)

def firstKey (j i : Nat) := (Canopy.selected j i).next
def firstTape (j i : Nat) (g : Bits) := tape (prefixGates j i) g

theorem tableOk {d j : Nat} (l : 2^j+1 ≤ d) (g : Bits) (i : Nat) (r : Bank) :
    Good d tableCode (Canopy.result g i j (held j r))
      (startBatch (Mask.addresses j i) (firstTape j i g) (firstKey j i) [] r) := by
  let m := ticks (2^j)
  let v := ticks j
  let z := firstTape j i g
  let k := evenKey (firstKey j i)
  let t := Canopy.saved j i
  have a := CloneOk z k t [false] [] m v (v::r) (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) l)
  have b := rangeOk (Nat.le_of_succ_le l) z k t [false] [] m v (v::r)
  have len : (names j i).value.length = 2^j := (leafNames j i).len
  rw [startBatch,Mask.phase,Mask.material,Mask.addresses]
  dsimp only
  rw [len]
  exact a.next b

def addressCode := frontCode ;; tableCode ;; Mask.batchCode

theorem addressOk {d i j : Nat} (h : Canopy.Space d j i)
    (a : Mask.Safe (Mask.addresses j i) d) (k : K (firstKey j i+2^j*j) ≤ d) (g : Bits) (r : Bank) :
    Good d addressCode (Canopy.entry g i j (blank r))
      (resultBatch (Mask.addresses j i) (firstTape j i g) (firstKey j i) [] ++ ([]::r)) := by
  have l : 2^j+1 ≤ d :=
    Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ (leafNames j i).len.symm)) a.width
  exact (prefixOk h l g r).next ((tableOk l g i r).next
    (Mask.batchOk a k (firstTape j i g) [] r))
#print axioms tableOk
#print axioms addressOk
end SatReview.Gen.Hist.VM.Roster
