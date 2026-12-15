import BypassWords
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
variable {a : Request} {d : Nat}
theorem midOk (h : Enough a d) (g : Bits) (r : Bank) :
    Good d Mid (afterWord (diff a) g (spare a [] r))
      (before (add a) (tape1 a g) (spare a (keyBus a) r)) := by
  rw [before,Job.entry,addWidth]
  exact MidOk (tape1 a g) (valKey (diff a).circuit.next) (keyBus a)
    (valKey (a.e+1)) (valKey (a.e+2)) (remaining a.qb (widthB a))
    (Trial.pack (diff a).circuit.value.fst []) (Trial.pack a.rank [])
    (Forge.binary a.qt) (Trial.pack a.body []) (Roster.ticks (widthB a)) r
    (carried h.first).right (keyShort (Start.earlier h.constants))
    (Nat.le_trans (tailSize _ _) h.qb) h.qt h.word (ticksFit h)

def readyPick (a : Request) (g : Bits) (r : Bank) :=
  (pick a).entry (tape2 a g) (valKey (a.e+1)) (valKey (a.e+2)) [] ++
  (Roster.ticks (pick a).w::spare a (keyBus a) r)

theorem lastOk (h : Enough a d) (g : Bits) (r : Bank) :
    Good d Last (afterWord (add a) (tape1 a g) (spare a (keyBus a) r))
      (readyPick a g r) := by
  rw [readyPick,pickWidth,afterWord,Job.arranged,show remaining (add a).v (add a).w = remaining a.qt (widthB a) from congrArg (remaining a.qt) (addWidth a)]
  exact LastOk (tape2 a g) (valKey (add a).circuit.next) (digitsOf (add a).circuit.value.snd)
    (valKey (a.e+1)) (valKey (a.e+2)) (remaining a.qt (widthB a))
    (Trial.pack (add a).circuit.value.fst []) (Trial.pack (diff a).circuit.value.fst [])
    (keyBus a) (Forge.binary a.qt) (Trial.pack a.body []) (Roster.ticks (widthB a)) r
    (carried h.second).right (carried h.first).right (Nat.le_trans (tailSize _ _) h.qt)
    h.sum h.copy (ticksFit h)
#print axioms midOk
#print axioms lastOk
end SatReview.Gen.Hist.VM.Bypass
