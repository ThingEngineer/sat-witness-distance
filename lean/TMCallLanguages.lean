import TMCallCompile
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
theorem pIff (L : Language) : TapeTM.poly L ↔ InP L := by
  refine ⟨?_,TapeTM.toP⟩
  intro h
  cases h with
  | intro m e => exact ⟨plainProgram m,fun x => (e x).trans (eqAccept m x).symm⟩

theorem npIff (L : Language) : TapeTM.verifier L ↔ InNP L := by
  refine ⟨?_,TapeTM.toNP⟩
  intro h
  cases h with
  | intro m p =>
    cases p with
    | intro c v =>
      refine ⟨plainProgram m,c,?_⟩
      intro x
      apply Iff.trans (v x)
      constructor
      · intro e
        cases e with
        | intro w a => exact ⟨w,a.left,(eqAccept _ _).mpr a.right⟩
      · intro e
        cases e with
        | intro w a => exact ⟨w,a.left,(eqAccept _ _).mp a.right⟩

theorem rpIff (L : Language) : TapeTM.random L ↔ InRP L := by
  refine ⟨?_,TapeTM.toRP⟩
  intro h
  cases h with
  | intro m v =>
    apply compiledRP (randomCode m) 5 (randomPrice m.clock).clock
    intro x
    exact ⟨_,_,randomRun m x,v x⟩

def sameP := ∀ L, TapeTM.poly L ↔ TapeTM.verifier L
def sameRP := ∀ L, TapeTM.random L ↔ TapeTM.verifier L
theorem pClasses : sameP ↔ PEqNP :=
  ⟨fun h L => (pIff L).symm.trans ((h L).trans (npIff L)),
   fun h L => (pIff L).trans ((h L).trans (npIff L).symm)⟩
theorem rpClasses : sameRP ↔ RPEqNP :=
  ⟨fun h L => (rpIff L).symm.trans ((h L).trans (npIff L)),
   fun h L => (rpIff L).trans ((h L).trans (npIff L).symm)⟩
#print axioms pIff
#print axioms npIff
#print axioms rpIff
#print axioms pClasses
#print axioms rpClasses
end SatReview.Gen.Hist.VM.TMCall
