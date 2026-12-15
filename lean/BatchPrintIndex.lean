import UnaryCalcLiteral
namespace SatReview.Gen.Hist.VM.BatchPrint
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def reg (b : Bool) := if b then 9 else 10
def idx (a : Args) (b : Bool) := if b then a.t else a.i
def atIndex (a : Args) (b : Bool) (k : Nat) : Args :=
  if b then ⟨a.x,k,a.i⟩ else ⟨a.x,a.t,k⟩

def indexFee (b : Bool) : Fee (fun a => idx a b) := by
  cases b with
  | false => exact cellSize
  | true => exact stepSize

theorem reset (a : Args) (b : Bool) : atIndex a b (idx a b) = a := by cases b <;> rfl

theorem bump (a : Args) (b : Bool) (z s : Bits) (r : Bank) (k : Nat) :
    Runs (Aff.push (reg b) false) (bank (atIndex a b k) z 0 s r) 1
      (bank (atIndex a b (k+1)) z 0 s r) := by
  let l : Bank := [z,Tableau.stem a.x,[],[],[],[],[],s,tally a.x.length]
  cases b with
  | true => exact pushRun l (tally k) (tally a.i::r) false
  | false => exact pushRun (l++[tally a.t]) (tally k) r false

theorem clear (a : Args) (b : Bool) (z s : Bits) (r : Bank) (k : Nat) :
    Runs (Query.empty (reg b)) (bank (atIndex a b k) z 0 s r) (k+1)
      (bank (atIndex a b 0) z 0 s r) := by
  let l : Bank := [z,Tableau.stem a.x,[],[],[],[],[],s,tally a.x.length]
  cases b with
  | true =>
    have e := Query.emptyRun l (tally k) (tally a.i::r)
    rw [tallyLen] at e
    exact e
  | false =>
    have e := Query.emptyRun (l++[tally a.t]) (tally k) r
    rw [tallyLen] at e
    exact e
#print axioms reset
#print axioms bump
#print axioms clear
end SatReview.Gen.Hist.VM.BatchPrint
