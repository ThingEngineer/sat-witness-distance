import DispatchCut
namespace SatReview.Gen.Hist.VM.Dispatch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def clear (i : Nat) : Piece := ⟨Query.empty i,(lin 1 1).clock⟩
theorem clearOk (x : Bank) (b : Bits) (r : Bank) :
    Active.RunsOn (Dispatch.clear x.length) (x++(b::r)) (x++([]::r)) := by
  have u : b.length ≤ (VM.pack (x++(b::r))).length :=
    Nat.le_trans (frameFits b r).left (packedTail x _)
  have t := (lin 1 1).covers (VM.pack (x++(b::r))).length
  rw [Nat.one_mul] at t
  exact (emptyRun x b r).grow (Nat.le_trans (Nat.succ_le_succ u) t)
def clean := Flow.join (Dispatch.clear 4) (Flow.join (Dispatch.clear 8)
  (Flow.join (Dispatch.clear 9) (Dispatch.clear 10)))
theorem cleanOk (x y z j t a s w n : Bits) :
    Active.RunsOn clean (x::y::z::j::t::a::[]::[]::s::w::n::[])
      (Enclose.start x y z j a (VM.zeros 3)) := by
  have h := clearOk [x,y,z,j] t [a,[],[],s,w,n]
  have i := clearOk [x,y,z,j,[],a,[],[]] s [w,n]
  have k := clearOk [x,y,z,j,[],a,[],[],[]] w [n]
  have l := clearOk [x,y,z,j,[],a,[],[],[],[]] n []
  exact Active.chain h (Active.chain i (Active.chain k l))
def request {f : Bits → Nat} (a : Calc f) (m : Program) :=
  Flow.join (cut a) (Flow.join clean (Enclose.call m))
def pending (x z j v : Bits) := Enclose.start x [] z j v (VM.zeros 3)
theorem requestOk {f : Bits → Nat} (a : Calc f) (m : Program) (h : Head) :
    Active.RunsOn (request a m) (Selector.start h [])
      (pending h.x (h.tape.drop (f h.y)) h.level (Enclose.response m h.y (h.tape.take (f h.y)))) := by
  let t := f h.y
  let z := h.tape.drop t
  let u := h.tape.take t
  have i := cleanOk h.x h.y z h.level (tally t) u (tally (Schedule.span h.y))
    (tally (Schedule.width h.y)) (tally (counts h.y).fst)
  exact Active.chain (cutOk a h) (Active.chain i (Enclose.total m h.x h.y z h.level u _))
#print axioms clearOk
#print axioms cleanOk
#print axioms requestOk
end SatReview.Gen.Hist.VM.Dispatch
