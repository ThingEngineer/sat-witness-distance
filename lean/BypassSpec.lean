import SocketLaw
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
structure Request where
  e : Nat
  i : Nat
  qb : Nat
  qt : Nat
  rank : Bus
  body : Bus

def widthB (a : Request) := a.rank.length
def diff (a : Request) : Job := ⟨a.e,a.i,a.rank,a.qb,true⟩
def add (a : Request) : Job :=
  ⟨a.e,(diff a).circuit.next,(diff a).circuit.value.fst,a.qt,false⟩
def pick (a : Request) : Pick :=
  ⟨consts a.e,(add a).circuit.next,(diff a).circuit.value.snd,(add a).circuit.value.fst,a.body⟩

theorem sumLen (a : Job) : a.circuit.value.fst.length = a.w :=
  plusLength _ _ _ _ _ _
theorem addWidth (a : Request) : (add a).w = widthB a := sumLen (diff a)
theorem pickWidth (a : Request) : (pick a).w = widthB a :=
  (sumLen (add a)).trans (addWidth a)

def traceB (a : Request) :=
  (diff a).records ++ ((add a).records ++ (pick a).records)

def circuitB (a : Request) :=
  tailSelect (consts a.e) (widthB a) a.qb a.qt a.rank a.body a.i

theorem stepIndex (a : Job) : a.circuit.next = a.i + 5*a.w := a.indexEq
theorem firstKey (a : Request) : (add a).i = a.i + 5*widthB a := stepIndex (diff a)
theorem secondKey (a : Request) : (pick a).i = a.i + 10*widthB a := by
  show (add a).circuit.next = _
  rw [stepIndex,firstKey,addWidth,Nat.add_assoc,← Rank.addProduct]
#print axioms sumLen
#print axioms addWidth
#print axioms pickWidth
#print axioms stepIndex
#print axioms firstKey
#print axioms secondKey
end SatReview.Gen.Hist.VM.Bypass
