import CharacterLow
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def swap (a t : Bool) := Forge.fork 3 (fun v => put 3 (update a t v))
def readT (a : Bool) := Forge.fork 2 (swap a)
def body := Forge.fork 1 readT
def state (w c y : Bits) (v : Bool) (r : Bank) := w::c::y::[v]::r
theorem bitStep (d : Nat) (w c y : Bits) (a t v : Bool) (r : Bank) :
    Forge.Walk d 1 body 1 (state w (true::a::c) (t::y) v r)
      (state w c y (update a t v) r) := by
  have e := write d [w,c,y] [] r (update a t v)
  have h := chooseBit [w,c,y] [] r v (fun z => put 3 (update a t z)) e
  have l := chooseBit [w,c] y ([v]::r) t (swap a) h
  exact once [w] (a::c) ((t::y)::[v]::r) (chooseBit [w] c ((t::y)::[v]::r) a readT l)
theorem runBits (d k a t : Nat) (w s : Bits) (v : Bool) (r : Bank) :
    Forge.Walk d 1 body k
      (state w (frame (Direct.word k a) s) (Direct.word k t) v r)
      (state w (false::s) [] (combine v (Walsh.character k a t)) r) := by
  induction k generalizing a t v with
  | zero => cases v <;> exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    rw [wordStep,wordStep,← recStep]
    have h := (bitStep d w (frame (Direct.word k (a/2)) s) (Direct.word k (t/2))
      (digit a 0) (digit t 0) v r).append (ih (a/2) (t/2) _)
    rw [Nat.add_comm 1] at h
    exact h
#print axioms bitStep
#print axioms runBits
end SatReview.Gen.Hist.VM.Character
