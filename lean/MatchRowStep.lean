import MatchRowFirst
namespace SatReview.Gen.Hist.VM.MatchRow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def pick (p : Bool) := Forge.fork 5 (MatchRow.maj p)
def issue := Forge.fork 4 pick
def body := Load ;; issue ;; Update ;; Signal.bump
def bitAt (x : Aux) (b : Bool) : Aux := ⟨x.id,b⟩
def station (g : Bits) (i : Nat) (a : Aux) (w s : Bits) (r : Bank) :=
  g::Signal.digit i::outKey a::[]::[a.pos]::w::s::r
theorem onceOk {d i : Nat} (a x : Aux) (b : Bool) (g w s : Bits) (r : Bank)
    (p : (outKey a).length ≤ d) (q : (outKey x).length ≤ d) (l : 2*(i+1) ≤ d) :
    Forge.Walk d 6 body 1 (station g i a (b::w) (token (outKey x) s) r)
      (station (emitted a (bitAt x b) i g) (i+1) (aux i) w s r) := by
  let k := Signal.digit i
  let z := emitted a (bitAt x b) i g
  have u : k.length ≤ d := Nat.le_trans (binSize _)
    (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) l)
  have h := majOk (i:=i) a (bitAt x b) g ([]::w::s::r) p q u
  have t := chooseBit [g,k,outKey a,outKey x,[]] w (s::r) b (MatchRow.maj a.pos) h
  have v := chooseBit [g,k,outKey a,outKey x] [] ((b::w)::s::r) a.pos pick t
  apply once [g,k,outKey a,[],[a.pos],b::w] (packetWord (outKey x) s) r
  exact (LoadOk g k (outKey a) [a.pos] (b::w) (outKey x) s r q).next
    (v.next ((UpdateOk z k (outKey a) (outKey x) (w::s::r) p q u).next
      (Signal.bumpOk l z (k::[]::[true]::w::s::r))))
#print axioms onceOk
end SatReview.Gen.Hist.VM.MatchRow
