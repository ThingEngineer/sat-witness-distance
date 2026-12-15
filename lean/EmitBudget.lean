import EmitFee
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def pairs := duo .a .b ++ duo .a .c ++ duo .b .c
theorem pairsPrice : Forge.price (render pairs) = ⟨474,1⟩ := by
  let X := duo .a .c ++ duo .b .c
  have u : Forge.price (render (duo .b .c)) = ⟨158,1⟩ := rfl
  have v : Forge.price (render X) = ⟨316,1⟩ := by
    have e : X = ⟨no .a,no .c,yes .z⟩::⟨yes .a,yes .c,no .z⟩::duo .b .c := rfl
    rw [e,render,seqC,render,seqC,u]
    rfl
  have e : pairs = ⟨no .a,no .b,yes .z⟩::⟨yes .a,yes .b,no .z⟩::X := rfl
  rw [e,render,seqC,render,seqC,v]
  rfl
theorem majPrice : Forge.price selectMaj = ⟨1008,1⟩ := by
  have a : Forge.price (render (majorityLines false)) = ⟨532,1⟩ := by
    have e : majorityLines false = declareLine .z::pairs := rfl
    rw [e,render,seqC,pairsPrice,declarePrice _ (by intro h; cases h)]
    rfl
  have b : Forge.price (render (majorityLines true)) = ⟨474,1⟩ := pairsPrice
  rw [selectMaj,choiceC,a,b]
  rfl

theorem outputsPrice : Forge.price outputsCode = ⟨50,2⟩ := rfl
theorem dispatchPrice : Forge.price dispatch = ⟨2285,1⟩ := by
  rw [dispatch,branchPrice,selectPin,branchPrice,selectRaw,branchPrice,selectLink,branchPrice,
    selectLogic,branchPrice,logicPrice,majPrice,bridgePrice,literalPrice,pinPrice,
    declarePrice _ (by intro h; cases h)]
  rfl
theorem stepPrice : Forge.price stepCode = ⟨2329,1⟩ := by
  rw [stepCode,seqC,seqC,dispatchPrice]
  rfl
theorem emitPrice : Forge.price mainCode = ⟨2382,2⟩ := by
  rw [mainCode,seqC,outputsPrice,gateLoop,mulC,stepPrice]
  rfl
def emitClock := mainCode.paid.clock
def emitter := timedDevice mainCode.code emitClock
theorem emitQuadratic : emitClock = ⟨2382,2⟩ := emitPrice
theorem emitPhysical : emitter.clock.power = 4 := by
  have u : (tightFee emitClock).clock.power = 4 := by rw [emitQuadratic]; rfl
  exact u
#print axioms pairsPrice
#print axioms majPrice
#print axioms outputsPrice
#print axioms dispatchPrice
#print axioms stepPrice
#print axioms emitPrice
#print axioms emitQuadratic
#print axioms emitPhysical
end SatReview.Gen.Hist.VM.Emit
