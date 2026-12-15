import IntakePlace
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def left (b w : Bits) (i : Nat) : Bank :=
  [[],[],b,[],w,[],[],[],[],[],[],[],unary i [],unary i [],[]]
def cursor (b w : Bits) (i : Nat) (x : Bits) (r : Bank) :=
  left b w i ++ (x::r)
def mark := Forge.put 12 true ;; Forge.put 13 true

theorem skipRun (d : Nat) (b w : Bits) (n : Nat) (x : Bits) (r : Bank) :
    Laps d 15 pass n (cursor b w 0 (unary n x) r) (cursor b w 0 x r) := by
  induction n with
  | zero => exact Forge.done d _ (left b w 0) x r
  | succ n ih => exact Forge.lap (left b w 0) (unary n x) r (idle _ _) ih

theorem markOk (d : Nat) (b w : Bits) (i : Nat) (x : Bits) (r : Bank) :
    Good d mark (cursor b w i x r) (cursor b w (i+1) x r) :=
  (write d [[],[],b,[],w,[],[],[],[],[],[],[]] (unary i []) (unary i []::[]::x::r) true).next
    (write d [[],[],b,[],w,[],[],[],[],[],[],[],unary (i+1) []] (unary i []) ([]::x::r) true)

theorem parseRun (d : Nat) (b w : Bits) (i n : Nat) (x : Bits) (r : Bank) :
    Laps d 15 mark n (cursor b w i (unary n x) r) (cursor b w (i+n) x r) := by
  induction n generalizing i with
  | zero => exact Forge.done d _ (left b w i) x r
  | succ n ih =>
    have p := ih (i+1)
    rw [Nat.add_right_comm i 1 n] at p
    exact Forge.lap (left b w i) (unary n x) r (markOk d b w i _ r) p
#print axioms skipRun
#print axioms markOk
#print axioms parseRun
end SatReview.Gen.Hist.VM.Intake
