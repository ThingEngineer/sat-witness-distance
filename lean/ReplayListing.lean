import ReplayMeaning
namespace SatReview.Gen.Hist.VM.Replay
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def listing := connect startCode.code (connect build.code (Series.code 0).code)

theorem joinCode (a b : Piece) : (Flow.join a b).code = connect a.code b.code := rfl
theorem iterCode (L : Nat) : (Series.code L).code = Forge.repeatCode 29 (Unroll.stage L).code := rfl
theorem fixed (L : Nat) : (Series.code L).code = (Series.code 0).code := by
  rw [iterCode,iterCode,Unroll.stage,Unroll.stage,joinCode,joinCode,Rebuild.whole,Rebuild.whole,
    joinCode,joinCode,Cross.runToBody,Cross.runToBody]
  repeat rw [joinCode]
  rw [Cross.search,Cross.search]

theorem sameCode (q : Chance) (m : Program) :
    (pipeline q m).code = listing := by
  rw [pipeline,joinCode,joinCode,device]
  dsimp only
  rw [fixed,listing]
  rfl
#print axioms joinCode
#print axioms iterCode
#print axioms fixed
#print axioms sameCode
end SatReview.Gen.Hist.VM.Replay
