import RosterClone
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def afterLeaves := Canopy.reserve ;; treeCode true ;; closeTop

theorem finishOk {d j i : Nat} (h : Canopy.Space d j i) (g : Bits) (r : Bank) :
    Good d afterLeaves (populated g j i ++ (markers j [false]::[]::r))
      (Canopy.result g i j r) := by
  let u := names j i
  let t := tape (declarations j i) g
  have b := reserveOk t u.next (Canopy.saved j i) (markers u.value.length [false])
    (markers j [false]) r h.save
  have c := treeExact true (i:=u.next) (xs:=u.value) (leafNames j i).len
    (namesShort h.leaves) h.room (Nat.le_of_succ_le h.height) t (Canopy.saved j i::r)
  have f := rootInfo true (xs:=u.value) (leafNames j i).len (namesShort h.leaves) h.room
  let y := Canopy.selected j i
  have k := closeOk y.next y.value (tape (treeGates j i) t) (Canopy.saved j i::r) f.right.left
  rw [Canopy.result,prefixGates,prior,tapeJoin,tapeJoin]
  exact b.next (c.next k)

def ticks (n : Nat) := markers n [false]
def blank (r : Bank) : Bank := []::[]::[]::[]::[]::[]::[]::r
def held (j : Nat) (r : Bank) : Bank :=
  [false]::[]::[]::ticks (2^j)::ticks j::[]::ticks j::r

def frontCode := leafCode ;; Preserve ;; afterLeaves

theorem prefixOk {d j i : Nat} (h : Canopy.Space d j i) (l : 2^j+1 ≤ d) (g : Bits) (r : Bank) :
    Good d frontCode (Canopy.entry g i j (blank r)) (Canopy.result g i j (held j r)) := by
  have a := leafCodeOk g (blank r) h.count h.height h.leaves
  have p := PreserveOk (tape (declarations j i) g) (evenKey (names j i).next)
    (Canopy.saved j i) (ticks (2^j)) (ticks j) r (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) l)
    (Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h.height)
  have z := finishOk h g (held j r)
  have len : (names j i).value.length = 2^j := (leafNames j i).len
  rw [populated,Grove.stage,len] at a z
  exact a.next (p.next z)
#print axioms finishOk
#print axioms prefixOk
end SatReview.Gen.Hist.VM.Roster
