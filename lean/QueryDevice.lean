import QueryCursor
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def device (P : Listing) (c : Clock) : Program :=
  ⟨linkedCode (closed P),(nativeFee c).clock⟩

theorem deviceRun {P : Listing} {x y : Bank} {n : Nat} (r : Runs P x n y) (c : Clock)
    (l : n ≤ c.bound (pack x).length) (coins : Bits) :
    run (device P c) (pack x) coins = (true,pack y) := by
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
    have z : t+1 ≤ fuel (device P c) (pack x) :=
      Nat.le_trans (Nat.succ_le_succ b.left) ((nativeFee c).covers _)
    cases Nat.le.dest z with
    | intro m eq =>
      rw [run,← eq,Nat.add_assoc,← entryZero (closed P),device]
      dsimp only
      rw [runPath b.right]
      exact haltExec (s:=cursor (closed P) ⟨P.length,y⟩)
        (linkedAt (stop P) 0 (.stop true) rfl) _ (Nat.le_add_right _ _) _
#print axioms deviceRun
end SatReview.Gen.Hist.VM.Query
