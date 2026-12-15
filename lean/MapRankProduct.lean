import MapRankClear
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def product := Flow.join Revise.counter (Flow.join Revise.product Clear)
def result (i : Nat) (z : Bits) (r : Bank) :=
  []::Forge.binary i::[]::[]::[]::[]::[]::[]::z::[]::[]::[]::[]::[]::r
theorem productOk (a b k : Nat) (z : Bits) (r : Bank) :
    Executes MapRank.product (data (Forge.binary a) (Forge.binary b) (Roster.ticks k) z r)
      (result (k*a+b) z r) := by
  let x := Forge.binary a
  let y := Forge.binary b
  let t := []::z::[]::[]::[]::[]::[]::r
  have h := Revise.multiplyOk x y k ([]::t)
  have e : times x k y = Forge.binary (k*a+b) := Revise.exactLimit _ _ _
  rw [e] at h
  exact Flow.link (Revise.count x y k t) (Flow.link h (ClearOk x _ (tally k) z r))
def endCodeP := Flow.join MapRank.sub (Flow.join MapRank.route MapRank.product)
def stop (a q x k p m : Nat) (z : Bits) (r : Bank) :=
  front (Forge.binary a) [decide (k < q)] (Forge.binary k) z (Forge.binary q)
    (Roster.ticks p) (Forge.binary x) ++ (Roster.ticks m::Roster.ticks p::r)
theorem finish (a q x k p m : Nat) (l : m ≤ p) (z : Bits) (r : Bank) :
    Executes endCodeP (MapRank.stop a q x k p m z r)
      (result (if k < q then p*k+a else (p-m)*q+x) z r) := by
  have u := subOk (Forge.binary a) [decide (k < q)] (Forge.binary k) z (Forge.binary q)
    (Forge.binary x) m p r l
  have t := switch (decide (k < q)) (Forge.binary a) (Forge.binary k) z
    (Forge.binary q) (Roster.ticks p) (Forge.binary x) (Roster.ticks (p-m)) r
  cases Nat.lt_or_ge k q with
  | inl e =>
    rw [if_pos e]
    rw [decide_eq_true e] at t u
    rw [MapRank.stop,decide_eq_true e]
    exact Flow.link u (Flow.link t (productOk k a p z r))
  | inr e =>
    have j := fun h => Nat.not_le_of_gt h e
    rw [if_neg j,MapRank.stop,decide_eq_false j]
    rw [decide_eq_false j] at t u
    exact Flow.link u (Flow.link t (productOk q x (p-m) z r))
#print axioms productOk
#print axioms finish
end SatReview.Gen.Hist.VM.MapRank
