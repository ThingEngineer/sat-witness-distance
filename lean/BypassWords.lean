import BypassLast
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def wordCode (s : Bool) := each 14 (oneDigit s) ;; each 15 Trial.turn
def before (a : Job) (g : Bits) (r : Bank) := a.entry g ++ (Roster.ticks a.w::r)
def afterWord (a : Job) (g : Bits) (r : Bank) := a.arranged g ++ ([]::r)
theorem wordOk {d : Nat} {a : Job} (h : a.Room d) (g : Bits) (r : Bank) :
    Good d (wordCode a.sub) (before a g r) (afterWord a g r) :=
  (a.exactWord h g (Roster.ticks a.w::r)).next (a.align h g [] r)

def spare (a : Request) (c : Bits) (r : Bank) :=
  c::Forge.binary a.qt::Trial.pack a.body []::Roster.ticks (widthB a)::r

def start (a : Request) (g : Bits) (r : Bank) :=
  g::valKey a.i::[]::[]::valKey (a.e+1)::valKey (a.e+2)::[]::[]::[]::[]::
  Forge.binary a.qb::[]::Trial.pack a.rank []::[]::[]::[]::spare a [] r

def keyBus (a : Request) := digitsOf (diff a).circuit.value.snd
def tape1 (a : Request) (g : Bits) := tape (diff a).records g
def tape2 (a : Request) (g : Bits) := tape (add a).records (tape1 a g)

variable {a : Request} {d : Nat}
theorem ticksFit (h : Enough a d) : (Roster.ticks (widthB a)).length ≤ d :=
  Nat.le_trans (Nat.le_of_eq (markersLen _ _)) h.width

theorem preOk (h : Enough a d) (g : Bits) (r : Bank) :
    Good d Prepare (start a g r) (before (diff a) g (spare a [] r)) :=
  PrepareOk g (valKey a.i) (valKey (a.e+1)) (valKey (a.e+2)) (Forge.binary a.qb)
    (Trial.pack a.rank []) (Forge.binary a.qt) (Trial.pack a.body []) (Roster.ticks (widthB a)) r
    (keyShort h.constants) (ticksFit h)
#print axioms wordOk
#print axioms ticksFit
#print axioms preOk
end SatReview.Gen.Hist.VM.Bypass
