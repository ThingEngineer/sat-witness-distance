import TrialRound
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
namespace Job
variable (a : Job)
def emitted := a.records ++ a.pick.records
theorem commit {d : Nat} (h : a.Room d) (k : K (a.i + 8*a.w) ≤ d)
    (v : (Forge.binary a.v).length ≤ d) (g q xs : Bits) (r : Bank) :
    Good d (arithmetic a.sub ;; QuotientBit) (a.beginWord g (q::xs::r))
      (finishRound a.e a.pick.circuit.next a.pick.circuit.value (tape a.emitted g)
        (packetWord (digitsOf a.circuit.value.snd) q) xs r) := by
  rw [emitted,tapeJoin]
  have b := a.arithmeticOk h k g (q::xs::r)
  exact b.next (QuotientBitOk a.circuit.value.snd (tape a.pick.records (tape a.records g))
    (valKey a.pick.circuit.next) (valKey (a.e+1)) (valKey (a.e+2))
    (remaining a.v a.w) (pack a.pick.circuit.value.reverse []) q (xs::r)
    (a.pickRoom h k).control.right (Nat.le_trans (tailSize a.v a.w) v))

theorem chooseBridge {w : Nat} (l : a.w = w) :
    a.pick.circuit.next = (Gen.choose a.z w a.circuit.value.snd a.circuit.value.fst
      a.xs a.circuit.next).next ∧
    a.pick.circuit.value = (Gen.choose a.z w a.circuit.value.snd a.circuit.value.fst
      a.xs a.circuit.next).value ∧
    a.pick.records = (chooseLog a.z w a.circuit.value.snd a.circuit.value.fst
      a.xs a.circuit.next).gates := by
  cases l
  rw [Pick.circuit,Pick.records,a.pickWidth]
  exact ⟨rfl,rfl,rfl⟩
end Job
#print axioms Job.commit
#print axioms Job.chooseBridge
end SatReview.Gen.Hist.VM.Trial
