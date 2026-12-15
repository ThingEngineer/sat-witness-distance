import RoundsCover
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {x y b j s : Bits} {t u : Nat} {v : HistoryState} {r : Bank}
theorem room (h : Cover x y b j s t u) (i : Nat)
    (p : (historyBits v).length ≤ u) (l : (VM.pack r).length ≤ u) :
    Flow.mass (Active.bank ⟨x,y,b.drop i,j⟩ t s v r) ≤ space u := by
  let cells := arena (Active.bank ⟨x,y,b.drop i,j⟩ t s v [])
  have a := Nat.le_trans (dropAtMost b i) h.a2
  have g : ∀ w, w ∈ cells → w.length ≤ u := by
    have u0 := h.a0
    have u1 := h.a1
    have u3 := h.a3
    have u4 := h.a4
    have u7 := h.a7
    have u8 := h.a8
    have u9 := h.a9
    have u10 := h.a10
    repeat (apply Series.cell; first | assumption | exact Nat.zero_le _)
    intro w e
    cases e
  exact Nat.le_trans (Series.rooms cells r g) (Nat.add_le_add_left l _)
theorem liftCover (h : Cover x y b j s t u) {d : Nat} (p : u ≤ d) :
    Cover x y b j s t d :=
  ⟨Nat.le_trans h.a0 p,
   Nat.le_trans h.a1 p,
   Nat.le_trans h.a2 p,
   Nat.le_trans h.a3 p,
   Nat.le_trans h.a4 p,
   Nat.le_trans h.a7 p,
   Nat.le_trans h.a8 p,
   Nat.le_trans h.a9 p,
   Nat.le_trans h.a10 p⟩
def unit (p : Piece) : Forge.Block := ⟨p.code,_,accounts p.clock⟩
def code (p : Piece) := each 48 (Rounds.unit p)
theorem turn {p : Piece} {a : Head} {z : Bank} {k : Nat}
    (g : Executes p (Active.bank a t s v (Roster.ticks k::r)) z)
    (l : Flow.mass (Active.bank a t s v (Roster.ticks k::r)) ≤ u) :
    Forge.Walk u 48 (unit p) 1 (Active.bank a t s v (Roster.ticks (k+1)::r)) z := by
  have f : Good u (unit p) (Active.bank a t s v (Roster.ticks k::r)) z :=
    ⟨Runs.grow g (monotoneClock p.clock l)⟩
  exact once (Active.bank a t s v []) (Roster.ticks k) r f
#print axioms room
#print axioms liftCover
#print axioms turn
end SatReview.Gen.Hist.VM.Rounds
