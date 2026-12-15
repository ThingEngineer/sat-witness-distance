import IntakeScan
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def decode := Forge.each 15 pass ;; Forge.each 15 mark
def decodeP : Piece := ⟨decode.code,Forge.price decode⟩
theorem decodeOk (b w : Bits) {n : Nat} (g : CNF n) (r : Bank) :
    Executes decodeP (cursor b w 0 (Tableau.stem (putCNF g [])) r)
      (cursor b w n (SelfReduce.body g) r) := by
  let x := putCNF g []
  let D := Flow.mass (cursor b w 0 (Tableau.stem x) r)
  have h : (Tableau.stem x).length ≤ D := by
    apply Flow.field (x:=cursor b w 0 (Tableau.stem x) r)
    unfold cursor left
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  rw [← UnaryCalc.stemLength] at h
  have t : x.length ≤ D := Nat.le_trans (Nat.le_add_left _ _) h
  have a := Forge.finish (skipRun D b w x.length x r) t
  have z := Forge.finish (parseRun D b w 0 n (SelfReduce.body g) r)
    (Nat.le_trans (declaredBound g []) t)
  rw [Nat.zero_add] at z
  exact Flow.charge (a.next z)

def input (x b : Bits) (r : Bank) := x::VM.zeros 16++(b::r)
def initP (m : Program) (d : Nat) :=
  Flow.join (countP m d) (Flow.join Place decodeP)
theorem initOk (m : Program) (d : Nat) {n : Nat} (g : CNF n) (b : Bits) (r : Bank) :
    Executes (initP m d) (input (putCNF g []) b r) (Restrict.ready m d g b ([]::r)) := by
  let x := putCNF g []
  let k := BoostSAT.calls d x.length
  let w := tally (BoostSAT.width m x.length)
  have h := countOk m d x ([]::[]::[]::[]::[]::[]::b::r)
  have a := PlaceOk (unary k []) (Tableau.stem x) w (tally x.length) b r
  have e := decodeOk b w g (Roster.ticks k::[]::r)
  have z : unary k [] = Roster.ticks k := Start.countMarks _ _
  rw [z] at a
  unfold counters at h
  rw [show unary (BoostSAT.calls d x.length) [] = Roster.ticks k from z] at h
  exact Flow.link h (Flow.link a e)
#print axioms decodeOk
#print axioms initOk
end SatReview.Gen.Hist.VM.Intake
