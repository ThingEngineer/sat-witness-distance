import QuotasCopy
namespace SatReview.Gen.Hist.VM.Quotas
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def more (h : Head) (m : Bits) (n : Nat) (r : Bank) :=
  Schedule.inputs h.y (m::Roster.ticks n::r)
def base (h : Head) (w : Bits) : Bank := [h.x,h.y,h.tape,h.level,w]
def add := Copy ;; each 5 (put 12 true)
def bank (h : Head) (m w : Bits) (k n : Nat) (r : Bank) :=
  desk h w k (more h m n r)
theorem count (d : Nat) (h : Head) (m w : Bits) (k n j : Nat) (r : Bank) :
    Forge.Walk d 5 (put 12 true) j
      (Quotas.base h w ++ (Roster.ticks j::[]::Roster.ticks k::more h m n r))
      (Quotas.base h w ++ ([false]::[]::Roster.ticks k::more h m (n+j) r)) := by
  induction j generalizing n with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ j ih =>
    let a := [h.x,h.y,h.tape,h.level,w,Roster.ticks j,[],Roster.ticks k,
      tally (Schedule.span h.y),tally (Schedule.width h.y),tally (counts h.y).fst,m]
    have t := once (Quotas.base h w) (Roster.ticks j) ([]::Roster.ticks k::more h m n r)
      (Forge.write d a (Roster.ticks n) r true)
    have z := t.append (ih (n+1))
    rw [Nat.add_comm 1 j,Nat.add_right_comm n 1] at z
    exact z
theorem addOk {d k : Nat} (h : Head) (m w : Bits) (n : Nat) (r : Bank)
    (p : (Roster.ticks k).length ≤ d) :
    Good d Quotas.add (bank h m w k n r) (bank h m w k (n+k) r) :=
  (CopyOk h.x h.y h.tape h.level w _ (more h m n r) p).next
    (Forge.Walk.exit (Quotas.base h w) [] ([]::Roster.ticks k::more h m (n+k) r)
      (Quotas.count d h m w k n k r) (Character.marks p))
#print axioms count
#print axioms addOk
end SatReview.Gen.Hist.VM.Quotas
