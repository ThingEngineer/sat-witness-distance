import BypassPrice
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def emitted (a : Request) :=
  Emit.expand (tailLog (consts a.e) (widthB a) a.qb a.qt a.rank a.body a.i).gates

theorem tailLaw {a : Request} {g : Bits} (h : Framed a g) (b : Env)
    (pins : Pins (consts a.e) b) (fb : a.qb < 2^widthB a) (ft : a.qt < 2^widthB a)
    (ok : valid b (emitted a)) :
    let out := (circuitB a).value
    out.length = widthB a ∧
    (unsigned b a.rank < a.qb → unsigned b out = unsigned b a.body) ∧
    (a.qb ≤ unsigned b a.rank → a.qt+(unsigned b a.rank-a.qb) < 2^widthB a →
      unsigned b out = a.qt+(unsigned b a.rank-a.qb)) := by
  rw [emitted,(tailLog (consts a.e) (widthB a) a.qb a.qt a.rank a.body a.i).agrees] at ok
  have u := tailCorrect pins rfl fb ft ok
  exact ⟨u.left,fun l => u.right.left l h.len,u.right.right⟩
#print axioms tailLaw
end SatReview.Gen.Hist.VM.Bypass
