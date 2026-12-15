import MaskSetup
namespace SatReview.Gen.Hist.VM.Mask
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy
structure Data where
  r : Nat
  xs : Signals
  ys : List Nat
  f : Nat → Nat

def material (a : Data) (r : Bank) :=
  markers a.xs.length [false]::markers a.r [false]::table a.ys::r
def phase (a : Data) (g : Bits) (i j : Nat) (v : Bits) :=
  restAt g i (Grove.stream a.xs []) j v (material a [])
def go := setup ;; columnCode
structure Safe (a : Data) (d : Nat) : Prop where
  positive : Every Grove.positive a.xs
  short : small d a.xs
  source : supplies d a.ys a.f 0 a.xs.length
  length : a.xs.length = 2^a.r
  width : a.xs.length+1 ≤ d
  height : a.r+1 ≤ d
  leaves : (Grove.stream a.xs []).length ≤ d
  tableSize : (table a.ys).length ≤ d

theorem oneColumn {a : Data} {d i j : Nat} (h : Safe a d) (l : j < a.r)
    (hi : K (i+2^a.r) ≤ d) (g v : Bits) (r : Bank) :
    let z := column a.r a.xs a.f j i
    Good d go (phase a g i j v ++ r)
      (phase a (tape (columnTrace a.r a.xs a.f j i).gates g) z.next (j+1)
        (signal z.value v) ++ r) := by
  let t := Grove.stream a.xs []
  have p := setupOk i g t (markers j [false]) v (markers a.xs.length [false])
    (markers a.r [false]) (table a.ys) r h.leaves
    (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h.width)
    (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h.height) h.tableSize
  have b := Nat.le_of_succ_le h.height
  exact p.next (columnOk a.xs a.ys a.f h.positive h.short h.source (Nat.le_trans l b)
    (Nat.le_of_succ_le h.width) h.length b hi g t v (material a r))
#print axioms oneColumn
end SatReview.Gen.Hist.VM.Mask
