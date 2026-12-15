import RestoreRankLoop
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def fee := applyBudget (Forge.price RestoreRank.code) spaceCost
def machine : Piece := ⟨RestoreRank.code.code,fee.clock⟩
def input (w n x : Nat) (ms : List MapData) (z : Bits) (r : Bank) :=
  cellsAt x (putList putMap ms z) w (Roster.ticks n::r)
def output (w n x : Nat) (z : Bits) (r : Bank) :=
  cellsAt x z w (Roster.ticks n::r)
variable {w n x k : Nat} {ms : List MapData}
theorem rebuildOk (h : Chain w ms k (2^n)) (j : x < k) (z : Bits) (r : Bank) :
    Executes machine (RestoreRank.input w n x ms z r) (output w n (rebuild w ms x) z r) := by
  let a := RestoreRank.input w n x ms z r
  let d := Flow.mass a
  let u := Roster.ticks n::r
  have g := Character.marks (k:=n) (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))
  have l : (putList putMap ms z).length ≤ d := Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  have p : (Roster.ticks (2^w)).length ≤ d := Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
  have b : (VM.pack u).length ≤ d := packedTail (arena (cellsAt x (putList putMap ms z) w [])) u
  have f := follow h (powMono g) j l p b
  have m := Nat.le_trans (listMinimum putMap mapMonotone ms z) l
  have t : ms.length ≤ space d := Nat.le_trans (Nat.le_succ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans m (Nat.le_add_left _ _)))
  have y := Forge.Walk.exit (RestoreRank.left (rebuild w ms x)) z (RestoreRank.right w u) f t
  exact y.sound.grow (Nat.le_trans (RestoreRank.code.paid.covers (space d)) (fee.covers d))
theorem exactRank (h : Chain w ms k (2^n)) (j : x < k) (z : Bits) (r : Bank) (coins : Bits) :
    run (Flow.program machine) (VM.pack (arena (RestoreRank.input w n x ms z r))) coins =
      (true,VM.pack (arena (output w n (rebuild w ms x) z r))) :=
  Flow.execute (rebuildOk h j z r) coins
#print axioms rebuildOk
#print axioms exactRank
end SatReview.Gen.Hist.VM.RestoreRank
