import StartPrice
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def startFee := applyBudget (Forge.price startCode) ((Budget.fixed 13).mul Budget.size)
def producer := timedDevice startCode.code startFee.clock

theorem registerRun {e : Nat} (g : CNF (e+1)) (v : HistoryState) (t : Bits) (r : Bank) :
    let x := incoming g v t r
    Runs startCode.code x (startFee.clock.bound (pack x).length) (outgoing g v t r) := by
  have a := paidSize g v.snd (historyData v) t r
  let s := (pack (incoming g v t r)).length
  exact (exactStart g v a.left a.right t r).grow (Nat.le_trans
    (startCode.paid.covers (13*s)) (startFee.covers s))

theorem startExact {e : Nat} (g : CNF (e+1)) (v : HistoryState) (t : Bits) (r : Bank)
    (coins : Bits) :
    run producer (pack (incoming g v t r)) coins = (true,pack (outgoing g v t r)) :=
  timedDeviceRun (registerRun g v t r) startFee.clock (Nat.le_refl _) coins

theorem quadraticFee : startFee.clock = ⟨339864,2⟩ := by
  unfold startFee
  rw [priceStart]
  rfl

theorem producerDegree : producer.clock.power = 4 := by
  have t : (tightFee startFee.clock).clock.power = 4 := by rw [quadraticFee]; rfl
  exact t

theorem sourceExact {e : Nat} (g : CNF (e+1)) (v : Nat) (u t : Bits) (r : Bank)
    (coins : Bits) :
    run producer (pack (inlet g v u t r)) coins =
      (true,pack (arena (finished e v t (sourceData g) u r))) := by
  have a := paidSize g v u t r
  let s := (pack (inlet g v u t r)).length
  have p := (startOk a.left a.right t (sourceData g) u r).sound
  have k := Nat.le_trans (startCode.paid.covers (13*s)) (startFee.covers s)
  exact timedDeviceRun p startFee.clock k coins
#print axioms registerRun
#print axioms startExact
#print axioms quadraticFee
#print axioms producerDegree
#print axioms sourceExact
end SatReview.Gen.Hist.VM.Start
