import DetGuestCopy
namespace SatReview.Gen.Hist.VM.DetGuest
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def collect := Flow.join (shift 5 2) (shift 2 0)
theorem collectOk (x y : Bits) (r : Bank) :
    Active.RunsOn collect ([]::x::[]::[]::[]::y::r) (y::x::[]::[]::[]::[]::r) := by
  have u : PairAt 5 2 (fun a b => []::x::b::[]::[]::a::r) :=
    ⟨fun b => ⟨[[],x,b,[],[]],r,rfl,fun _ => rfl⟩,
      fun a => ⟨[[],x],[]::[]::a::r,rfl,fun _ => rfl⟩⟩
  have v : PairAt 2 0 (fun a b => b::x::a::[]::[]::[]::r) :=
    ⟨fun b => ⟨[b,x],[]::[]::[]::r,rfl,fun _ => rfl⟩,
      fun a => ⟨[],x::a::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩
  have z := Active.chain (shiftOk u y) (shiftOk v (rev y []))
  rw [undo] at z
  exact z

def wrapped (p : Program) := Flow.join DetGuest.copy (Flow.join (Enclose.invoke p) collect)
def result (p : Program) (x : Bits) := (run p x []).snd
theorem total (p : Program) (x : Bits) :
    Active.RunsOn (wrapped p) (x::VM.zeros 8) (result p x::x::VM.zeros 7) := by
  have t := oracleRun p x [[]]
  let z : Bank := [[],x,[],[],x,[],[],[],[]]
  have u := Bypass.component (x:=x) (r:=z) (.tail _ (.head _))
  have v := Nat.le_trans ((oracleBudget p.clock).covers x.length)
    (monotoneClock (oracleBudget p.clock).clock u)
  have w : Active.RunsOn (Enclose.invoke p) z [[],x,[],[],[],result p x,[],[],[]] :=
    runSafe [[],x,[],[]] (Runs.grow t v)
  exact Active.chain (copyOk x (VM.zeros 4))
    (Active.chain w (collectOk x (result p x) (VM.zeros 3)))
#print axioms collectOk
#print axioms total
end SatReview.Gen.Hist.VM.DetGuest
