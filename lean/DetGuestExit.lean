import DetGuestTotal
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def exit (G : Listing) := G.map (relocate 0) ++ [Ins.take 2 (G.length+12) 0 0]
theorem finish {G : Listing} {x y : Bits} {t : Nat}
    (h : Runs G (x::VM.zeros 8) t (y::x::VM.zeros 7)) :
    Route (DetGuest.exit G) (proposalStart 4 x []) (t+1) (proposalEnd (DetGuest.exit G) x y (VM.zeros 4)) := by
  have l := placed (DetGuest.exit G)
  unfold DetGuest.exit at l
  have u := (placedParts l).right
  rw [mapLen,Nat.zero_add] at u
  have a := h.atPC (p:=0) (placedParts l).left
  rw [Nat.zero_add] at a
  have b : At (DetGuest.exit G) G.length (.take 2 (G.length+12) 0 0) := u 0 _ rfl
  have e : (DetGuest.exit G).length = G.length+1 := by
    unfold DetGuest.exit
    rw [lenCat,mapLen]
    rfl
  unfold proposalEnd
  rw [e]
  exact a.join (Route.one (Step.take [y,x] [] (VM.zeros 6) b))

def allowance (p : Program) :=
  together (applyBudget (wrapped p).clock (lin 2 (1+(VM.pack (VM.zeros 8)).length))) (Budget.fixed 1)

theorem producer (p : Program) :
    Produces noCoins (DetGuest.exit (wrapped p).code) 4 (allowance p).clock (fun x _ => result p x) := by
  intro x b e
  have z : b = [] := by
    cases b with
    | nil => rfl
    | cons v b => exact False.elim (Nat.succ_ne_zero _ (show b.length+1 = 0 from e))
  rw [z]
  refine ⟨VM.zeros 4,?_⟩
  have u : (VM.pack (x::VM.zeros 8)).length ≤ 2*x.length+(1+(VM.pack (VM.zeros 8)).length) := by
    rw [VM.pack,frameLength,Nat.add_assoc]
    exact Nat.le_refl _
  exact Route.weaken (finish (Runs.grow (total p x) (monotoneClock (wrapped p).clock u)))
    ((allowance p).covers _)
#print axioms finish
#print axioms producer
end SatReview.Gen.Hist.VM.DetGuest
