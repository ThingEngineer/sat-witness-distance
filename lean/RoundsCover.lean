import RoundsStorage
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
structure Cover (x y b j s : Bits) (t u : Nat) : Prop where
  a0 : x.length ≤ u
  a1 : y.length ≤ u
  a2 : b.length ≤ u
  a3 : j.length ≤ u
  a4 : (tally t).length ≤ u
  a7 : s.length ≤ u
  a8 : (tally (Schedule.span y)).length ≤ u
  a9 : (tally (Schedule.width y)).length ≤ u
  a10 : (tally (counts y).fst).length ≤ u
def input (x y b j s : Bits) (t k : Nat) (v : HistoryState) (r : Bank) :=
  Active.bank ⟨x,y,b,j⟩ t s v (Roster.ticks k::r)
variable (x y b j s : Bits) (t k : Nat) (v : HistoryState) (r : Bank)
theorem fits :
    Cover x y b j s t (Flow.mass (Rounds.input x y b j s t k v r)) := by
  let z := Rounds.input x y b j s t k v r
  exact ⟨Flow.field (x:=z) (.head _),
    Flow.field (x:=z) (.tail _ (.head _)),
    Flow.field (x:=z) (.tail _ (.tail _ (.head _))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.head _)))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),
    Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))⟩
theorem tail :
    (VM.pack (Roster.ticks k::r)).length ≤ Flow.mass (Rounds.input x y b j s t k v r) :=
  packedTail (arena (Active.bank ⟨x,y,b,j⟩ t s v [])) _
theorem tailLess {i u : Nat} (l : i ≤ k) (h : (VM.pack (Roster.ticks k::r)).length ≤ u) :
    (VM.pack (Roster.ticks i::r)).length ≤ u := by
  rw [frameCost,Roster.ticks,markersLen] at h ⊢
  exact Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_succ
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right l _))) _) h
theorem count {u : Nat} (h : (VM.pack (Roster.ticks k::r)).length ≤ u) : k ≤ u :=
  Character.marks (Nat.le_trans (Bypass.component (List.Mem.head _)) h)
#print axioms fits
#print axioms tail
#print axioms tailLess
#print axioms count
end SatReview.Gen.Hist.VM.Rounds
