import CanopyReserve
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def selected (j i : Nat) := tree j true (names j i).value (names j i).next
def treeGates (j i : Nat) :=
  (treeLog j true (names j i).value (names j i).next).gates
def saved (j i : Nat) := Grove.stream (names j i).value []
def prior (j i : Nat) := declarations j i ++ treeGates j i

structure Space (d j i : Nat) : Prop where
  count : 2^j ≤ d
  height : j+1 ≤ d
  keys : K (i+2^j+2^j) ≤ d
  copy : (2*K (i+2^j)+2)*2^j ≤ d

variable {d j i : Nat}
theorem Space.leaves (h : Space d j i) : K (i+2^j) ≤ d :=
  Nat.le_trans (kMono (Nat.le_add_right _ _)) h.keys

theorem Space.save (h : Space d j i) : (saved j i).length ≤ d := by
  have t := streamBound _ (namesShort (i:=i) (j:=j) (Nat.le_refl _))
  have len : (names j i).value.length = 2^j := (leafNames j i).len
  rw [len] at t
  exact Nat.le_trans t h.copy

theorem Space.room (h : Space d j i) : K ((names j i).next + 2^j) ≤ d := by
  have eqn : (names j i).next = i+2^j := (leafNames j i).next
  rw [eqn]
  exact h.keys

def treePhase := leafCode ;; reserve ;; treeCode true
def rootedAt (g : Bits) (j i : Nat) (r : Bank) :=
  let t := selected j i
  Grove.stage (tape (prior j i) g) t.next [t.value] ++ ([]::saved j i::r)

theorem phaseOk (h : Space d j i) (g : Bits) (r : Bank) :
    Good d treePhase (entry g i j r) (rootedAt g j i r) := by
  have a := leafCodeOk g r h.count h.height h.leaves
  let u := names j i
  let t := tape (declarations j i) g
  have b := reserveOk t u.next (saved j i) (markers u.value.length [false])
    (markers j [false]) r h.save
  have c := treeExact true (i:=u.next) (xs:=u.value) (leafNames j i).len
    (namesShort h.leaves) h.room (Nat.le_of_succ_le h.height) t (saved j i::r)
  rw [rootedAt,prior,tapeJoin]
  exact a.next (b.next c)
#print axioms Space.leaves
#print axioms Space.save
#print axioms Space.room
#print axioms phaseOk
end SatReview.Gen.Hist.VM.Canopy
