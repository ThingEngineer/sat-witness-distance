import MeasureTranslate
namespace SatReview.Gen.Hist.VM.Measure
open Names Iso Aff OutputLaw
structure Experiment where
  slots : Nat
  reply : Response
def machine (m : Program) (x : Bits) : Experiment :=
  ⟨fuel m x,fun b => (run m x b).snd⟩
def tape (m : TapeTM.Machine) (x : Bits) : Experiment :=
  ⟨m.clock.bound x.length,fun b => (TapeTM.result m x b).snd⟩
def change (k : Response) (e : Experiment) : Experiment := ⟨e.slots,fun b => k (e.reply b)⟩
structure Match (a b : Experiment) : Prop where
  fixed : a.reply [] = b.reply []
  law : Same a.slots a.reply b.slots b.reply
variable {a b c : Experiment}

theorem combine (p : Match a b) (q : Match b c) : Match a c :=
  ⟨p.fixed.trans q.fixed,compose p.law q.law⟩
theorem alter (p : Match a b) (k : Response) : Match (Measure.change k a) (Measure.change k b) :=
  ⟨congrArg k p.fixed,Measure.map p.law k⟩
theorem exportVM (m : Program) (x : Bits) :
    Match (Measure.machine m x) (tape (TapeTM.translate m) x) :=
  ⟨congrArg Prod.snd (TapeTM.exactRun m x []).symm,translateLaw m x⟩
theorem packTM (m : TapeTM.Machine) (x : Bits) (p : Program)
    (h : (run p x []).snd = (TapeTM.result m x []).snd)
    (a : Same (m.clock.bound x.length) (fun b => (TapeTM.result m x b).snd)
      (fuel p x) (fun b => (run p x b).snd)) :
    Match (tape m x) (Measure.machine p x) := ⟨h.symm,a⟩

theorem exportTM (m : TapeTM.Machine) (x : Bits) :
    Match (tape m x) (Measure.machine (TMCall.machineOut m) x) :=
  packTM m x (TMCall.machineOut m) (TMCall.exactOutput m x) (importLaw m x)

def reply (m : Program) (x : Bits) (k : Response) (b : Bits) :=
  k (run m x (b.take (fuel m x))).snd

theorem adapt {C D : Clock} {P : Listing} {j : Nat} {x y : Bits} {m : Program} {k : Response}
    (l : fuel m x ≤ C.bound y.length) (h : Client C D P j y (reply m x k)) :
    Match (Measure.change k (Measure.machine m x)) (Measure.machine (OutputLaw.driver C D P j) y) := by
  constructor
  · have e := OutputLaw.empty h
    unfold reply at e
    cases Nat.le.dest l with
    | intro z w =>
      rw [← w,(BoostSAT.zeros _ _).left,run,run,zeroTape] at e
      exact e.symm
  · exact compose (padded (fun b => k (run m x b).snd) l) (Measure.physical h)
#print axioms combine
#print axioms alter
#print axioms exportVM
#print axioms packTM
#print axioms exportTM
#print axioms adapt
end SatReview.Gen.Hist.VM.Measure
