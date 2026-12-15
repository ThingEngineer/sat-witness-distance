import DirectReduction
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- A testable standalone interface. Empty output means defer to voting.
-- A miss emits [false]. A hit emits true followed by all assignment bits.
def tag : Reply → Bits
  | .miss _ => [false]
  | .hit w => true::w

def report (L : Nat) (y : Bits) :=
  if Selector.choose L y then [] else tag (recover y [])

def gate : Listing :=
  [Ins.take 4 1 1 115] ++ (code.map (relocate 1) ++
    [Ins.put 0 false 116,Ins.put 0 true 116,Ins.take 1 116 115 115])

theorem gateLen : gate.length = 116 := by
  unfold gate
  rw [lenCat,lenCat,mapLen,layout]
  rfl

theorem embedded : Includes gate 1 code :=
  (placedParts (placedParts (a:=[Ins.take 4 1 1 115])
    (b:=code.map (relocate 1) ++ [Ins.put 0 false 116,Ins.put 0 true 116,
      Ins.take 1 116 115 115]) (placed gate)).right).left

theorem exitTag (v : Reply) (a : ∀ b, v = .miss b → [] = b) :
    Route gate (moved 1 (trialReturn code 6 0 [] v)) 1 ⟨gate.length,tag v::zeros 10⟩ := by
  rw [gateLen]
  cases v with
  | miss b =>
    rw [← a b rfl]
    exact put0 (show At gate 113 (.put 0 false 116) from rfl) [] (zeros 10)
  | hit w =>
    exact put0 (show At gate 114 (.put 0 true 116) from rfl) w (zeros 10)

theorem defer (y : Bits) :
    Route gate ⟨115,[]::y::zeros 9⟩ (y.length+1) ⟨gate.length,zeros 11⟩ := by
  rw [gateLen]
  have a : At gate 115 (.take 1 116 115 115) := rfl
  induction y with
  | nil => exact take1 a [] [] _
  | cons v y ih =>
    rw [List.length_cons,Nat.add_comm (Nat.succ y.length)]
    cases v <;> exact (take1 a [] (_::y) _).join ih
#print axioms gateLen
#print axioms embedded
#print axioms exitTag
#print axioms defer
end SatReview.Gen.Hist.VM.Direct
