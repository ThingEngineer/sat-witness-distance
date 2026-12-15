import FlowLayout
namespace SatReview.Gen.Hist.VM.Flow
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def pipeline := join front (join clockwise (join flipP layout))
def divided (a : Data) := Divider.resultD (plan a)
def written (a : Data) (g : Bits) := tape (Divider.traceD (plan a)) g
def reserved (a : Data) (r : Bank) :=
  valKey (a.e+1)::valKey (a.e+2)::Forge.binary (a.m.q*2^a.j)::
  Forge.binary (a.m.q*a.m.kept.length)::Trial.pack (divided a).value.fst []::
  Roster.ticks a.n::Trial.pack a.x.reverse []::r
def prepared (a : Data) (g : Bits) (r : Bank) :=
  Socket.beforeLookup (written a g) (divided a).next a.j a.m.kept (divided a).value.snd
    (reserved a r)

theorem pipeOk {a : Data} {g : Bits} (h : Divider.Framed (plan a) g) (r : Bank) :
    Executes pipeline (entry a g r) (prepared a g r) := by
  let p := plan a
  let i := (divided a).next
  let z := valKey (a.e+1)
  let o := valKey (a.e+2)
  let q := Trial.pack (divided a).value.fst []
  let addr := (divided a).value.snd
  let u := Divider.stable (Divider.capacityOk h (saved a r)) (Divider.widthD p) (Nat.le_refl _)
  have l : 0 < p.i := Nat.lt_of_lt_of_le (Nat.succ_pos _) h.allocated
  have pos : 0 < i := Nat.lt_of_lt_of_le l (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq u.fresh.symm))
  have b := clockwiseOk (written a g) (valKey i) z o (Trial.pack addr.reverse []) q
    (Roster.ticks a.n) (Forge.binary a.m.kept.length) (saved a r)
  have c := flipOk (n:=a.n) (written a g) (valKey i) z o q (saved a r) addr
    u.remainder u.length
  have e := layoutOk (written a g) i a.j a.m.kept addr z o (Forge.binary (a.m.q*2^a.j))
    (Forge.binary (a.m.q*a.m.kept.length)) q (Roster.ticks a.n) (Trial.pack a.x.reverse []) r pos
  exact link (frontOk h r) (link b (link c e))

theorem pipeExact {a : Data} {g : Bits} (h : Divider.Framed (plan a) g) (r : Bank)
    (coins : Bits) :
    run (program pipeline) (VM.pack (arena (entry a g r))) coins =
      (true,VM.pack (arena (prepared a g r))) := execute (pipeOk h r) coins
#print axioms pipeOk
#print axioms pipeExact
end SatReview.Gen.Hist.VM.Flow
