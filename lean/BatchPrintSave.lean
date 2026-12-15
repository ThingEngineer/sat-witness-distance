import BatchPrintIndex
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def store (b : Bool) := connect (Query.transfer (reg b) 4) Schedule.saveCount
def storeTime (k : Nat) := (2*k+1)+Schedule.saveTime k
theorem storeRun (a : Args) (b : Bool) (z s : Bits) (r : Bank) :
    Runs (store b) (bank a z 0 s r) (storeTime (idx a b))
      (bank (atIndex a b 0) z 0 (Schedule.counter (idx a b) s) r) := by
  let u : Bank := [z,Tableau.stem a.x,[],[]]
  let v : Bank := [[],[],s,tally a.x.length]
  have h (p q : Bank) (k : Nat) :
      Runs (Query.transfer ((u++([]::p)).length) 4) (u++([]::(p++(tally k::q))))
        (2*k+1) (u++(tally k::(p++([]::q)))) := by
    let f := fun x y : Bits => u++(y::(p++(x::q)))
    have a : ∀ y, Query.Port (u++([]::p)).length (fun x => f x y) := by
      intro y
      refine ⟨u++(y::p),q,rfl,?_⟩
      intro w
      rfl
    have t := Query.transferRun (i:=(u++([]::p)).length) (j:=4) f a
      (fun x => ⟨u,p++(x::q),rfl,fun _ => rfl⟩) (tally k) []
    rw [Query.tallyRev,tallyLen] at t
    exact t
  have d : Runs (Query.transfer (reg b) 4) (bank a z 0 s r)
      (2*idx a b+1) (bank (atIndex a b 0) z (idx a b) s r) := by
    cases b with
    | true => exact h v (tally a.i::r) a.t
    | false => exact h (v++[tally a.t]) r a.i
  exact d.thenRun (saveCountRun (UnaryCalc.head (atIndex a b 0) z) _ s (fields (atIndex a b 0) r))
#print axioms storeRun
end SatReview.Gen.Hist.VM.BatchPrint
