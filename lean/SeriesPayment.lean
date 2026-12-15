import SeriesCapacity
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def unit (L : Nat) : Forge.Block :=
  ⟨(Unroll.stage L).code,_,accounts (Unroll.stage L).clock⟩
def code (L : Nat) := each 29 (unit L)
variable {n L s : Nat} {a : JobH} {g : Bits} {f : CNF n} {r : Bank}

theorem paid (h : Valid a g f L) (b : Cover a g (putCNF f []) r s)
    {k : Nat} (l : k < a.maps.length) :
    Flow.mass (Unroll.raw (item a k) (traceH a g k) (putCNF f []) (encoded a (k+1)) r) ≤
      space s := by
  have w := Nat.le_of_lt l
  have p := Nat.le_trans (monotoneTape a g w) b.finalTape
  have q := (invariant h k).frame
  have z : (part a k).next ≤ s := Nat.le_trans q.written p
  have u : K s ≤ bound s := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have v := Nat.le_trans (kMono z) u
  have e : K (a.e+2) ≤ bound s := Nat.le_trans (kMono q.allocated) v
  have m : s ≤ bound s := Nat.le_trans (Nat.le_succ _) (ample _)
  have t := Nat.le_trans (shorter a w) b.history
  rw [streamStep a l] at t
  have j : (Roster.ticks a.j).length ≤ bound s := Nat.le_trans
    (Nat.le_of_eq (markersLen _ _)) (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans h.width b.width))
      (ample _))
  exact layout _ _ _ _ _ _ _ _ _ r j (Nat.le_trans p m) (keyShort v)
    (keyShort (Start.earlier e)) (keyShort e) (rankFits h b w)
    (Nat.le_trans (Nat.le_of_eq (markersLen a.n [false])) (Nat.le_trans b.width m))
    (Nat.le_trans b.source m) (Nat.le_trans (Nat.le_of_succ_le t) m) b.rest
#print axioms paid
end SatReview.Gen.Hist.VM.Series
