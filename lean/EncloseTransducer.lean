import EncloseResult
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def work (q : Chance) (m : Program) :=
  Flow.join Enclose.unpack (Flow.join (Launch.full q m) result)
def capacity := lin 2 (1+(VM.pack (VM.zeros 52)).length)
def charge (p : Piece) := applyBudget p.clock capacity
def guest (p : Piece) := Aff.transducer p.code 52 (Enclose.charge p).clock
theorem pay {p : Piece} {x y : Bits} {r : Bank}
    (h : Active.RunsOn p (x::VM.zeros 52) (y::r)) (b : Bits) :
    run (guest p) x b = (true,y) := by
  have u : (VM.pack (x::VM.zeros 52)).length ≤ 2*x.length+(1+(VM.pack (VM.zeros 52)).length) := by
    rw [VM.pack,frameLength,Nat.add_assoc]
    exact Nat.le_refl _
  have w := Nat.le_trans (monotoneClock p.clock u) ((Enclose.charge p).covers _)
  exact Aff.rawResult (P:=p.code) (k:=52) (d:=(Enclose.charge p).clock) (r:=r) (h.weaken w) b
def machine (q : Chance) (m : Program) := guest (Enclose.work q m)
theorem clocked {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (h : Width g) (l : fitsAddress q g) (b : Bits)
    (e : b.length = coinBudget q m (instanceAt q g)) (z coins : Bits) :
    let d := instanceAt q g
    run (machine q m) (payload (putCNF g []) (b++z)) coins =
      (true,tag (votedWitness q m d g b)) := by
  let d := instanceAt q g
  let y := putCNF g []
  let v := votedWitness q m d g b
  let t := blockWidthFor q m d
  let a : Head := ⟨[],y,z,[]⟩
  have u := Launch.suffix g q m h l b e z [] [] []
  have k := Active.chain (unpackOk y (b++z))
    (Active.chain (p:=Launch.full q m) u (resultOk a t v))
  exact pay (p:=Enclose.work q m) (r:=[]::[]::[]::Harvest.done a t [] [] []) k coins
#print axioms pay
#print axioms clocked
end SatReview.Gen.Hist.VM.Enclose
