import EmitSATGate
namespace SatReview.Gen.Hist.VM.EmitSAT
open Names Iso Aff Selector Schedule SatReview.Gen.Hist.VM.UnaryCalc
def forbid (p : Tableau.Spec) (i : Nat) :
    Prints (fun a => Clauses.forbid p.code (p.time.bound a.x.length) i) := by
  unfold Clauses.forbid
  cases Tableau.success p.code i with
  | true => exact blank
  | false => exact ban (ctrl (UnaryCalc.bound p.time) (Expr.const i))

def printAll (p : Tableau.Spec) : Prints (fun a => Clauses.rows p a.x) :=
  let core := BatchPrint.batch true (UnaryCalc.bound p.time) (transition p)
  let last := EmitSAT.fixed (EmitSAT.forbid p) (p.code.length+1)
  UnaryCalc.join (EmitSAT.start p) (UnaryCalc.join core last)

def program (p : Tableau.Spec) := (printAll p).cat (bitOut false)
def initialArgs (x : Bits) : Args := ⟨x,0,0⟩
def initialBank (x : Bits) (r : Bank) := bank (initialArgs x) [] 0 [] r
def finishBank (p : Tableau.Spec) (x : Bits) (r : Bank) :=
  bank (initialArgs x) (Numbered.body (Clauses.rows p x)) 0 [] r
theorem exactBody (p : Tableau.Spec) (x : Bits) (r : Bank) :
    Runs (program p).code (initialBank x r) ((program p).fee.clock.bound x.length)
      (finishBank p x r) := by
  have e := (program p).run (initialArgs x) [] [] r
  dsimp only at e
  have l : UnaryCalc.Fits (initialArgs x) x.length := ⟨Nat.le_refl _,Nat.zero_le _,Nat.zero_le _⟩
  have u := (program p).fee.pays (initialArgs x) x.length l
  rw [UnaryCalc.close] at e
  exact Runs.grow e u
#print axioms exactBody
end SatReview.Gen.Hist.VM.EmitSAT
