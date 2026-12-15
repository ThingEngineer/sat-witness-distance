import RebuildLog
namespace SatReview.Gen.Hist.VM.Rebuild
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def finishP := Flow.join arrange (Flow.join flipP (Flow.join bypassP cleanup))
def whole (L : Nat) := Flow.join (Cross.runToBody L) finishP
variable {n L : Nat} {a : Flow.Data} {g : Bits} {f : CNF n}

theorem finalRun (h : Cross.Legal a g f L) (r : Bank) :
    Executes finishP (Cross.ready a g r) (exitBank a g r) := by
  have e := resetOk a g r
  have w : Bypass.widthB (request a) = a.n+1 := h.frame.exactLength
  rw [w,← sameBank] at e
  exact Flow.link (position a g r) (Flow.link (flipRank h r) (Flow.link (passOk h r) e))

theorem mapRun (h : Cross.Legal a g f L) (r : Bank) :
    Executes (whole L) (Cross.start a g (putCNF f []::r)) (exitBank a g (putCNF f []::r)) :=
  Flow.link (Cross.runs h r) (finalRun h (putCNF f []::r))

theorem mapMachine (h : Cross.Legal a g f L) (r : Bank) (coins : Bits) :
    run (Flow.program (whole L)) (VM.pack (arena (Cross.start a g (putCNF f []::r)))) coins =
      (true,VM.pack (arena (exitBank a g (putCNF f []::r)))) :=
  Flow.execute (mapRun h r) coins

theorem mapMeaning {now old : Nat} (h : Cross.Legal a g f L) (b : Env)
    (s : Hist.Step a.j a.m now old) (p : Pins (consts a.e) b)
    (w : a.j < a.n+1) (fit : old < 2^(a.n+1)) (l : unsigned b a.x < now)
    (v : valid b (Emit.expand (records a))) :
    (restored a).value.length = a.n+1 ∧
    unsigned b (restored a).value = phi a.j a.m (unsigned b a.x) := by
  rw [emitted] at v
  have pos : 0 < a.i := Nat.lt_of_lt_of_le (Nat.succ_pos _) h.frame.allocated
  exact restoreValue s pos p w fit h.frame.exactLength l v
#print axioms finalRun
#print axioms mapRun
#print axioms mapMachine
#print axioms mapMeaning
end SatReview.Gen.Hist.VM.Rebuild
