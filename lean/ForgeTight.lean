import ForgeCubic
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def timedDevice (P : Listing) (c : Clock) : Program :=
  ⟨linkedCode (closed P),(tightFee c).clock⟩

theorem timedDeviceRun {P : Listing} {x y : Bank} {n : Nat} (r : Runs P x n y) (c : Clock)
    (l : n ≤ c.bound (pack x).length) (coins : Bits) :
    run (timedDevice P c) (pack x) coins = (true,pack y) := by
  have h : Includes (closed P) 0 P :=
    (placedParts (a:=P.map (relocate 0)) (b:=[Ins.halt true]) (placed (closed P))).left
  have u := (r.grow l).atPC h
  rw [Nat.zero_add] at u
  have a : fits (space c (pack x).length) ⟨0,x⟩ (c.bound (pack x).length) := by
    unfold fits size space
    dsimp only
    rw [distanceEq]
    exact Nat.le_refl _
  cases cursorRoute u a with
  | intro t b =>
    have z : t+1 ≤ fuel (timedDevice P c) (pack x) :=
      Nat.le_trans (Nat.succ_le_succ b.left) ((tightFee c).covers _)
    cases Nat.le.dest z with
    | intro m eq =>
      rw [run,← eq,Nat.add_assoc,← entryZero (closed P),timedDevice]
      dsimp only
      rw [runPath b.right]
      exact haltExec (s:=cursor (closed P) ⟨P.length,y⟩)
        (linkedAt (stop P) 0 (.stop true) rfl) _ (Nat.le_add_right _ _) _

def builder := timedDevice produce.code registerFee.clock

theorem builderExact (x : Input) (r : Bank) (coins : Bits) :
    run builder (pack (arena (dataFor x r))) coins =
      (true,pack (arena (result x r))) :=
  timedDeviceRun (preparedRows x r) registerFee.clock (Nat.le_refl _) coins

theorem builderDegree : builder.clock.power = 6 := degreeSix
#print axioms timedDeviceRun
#print axioms builderExact
#print axioms builderDegree
end SatReview.Gen.Hist.VM.Forge
