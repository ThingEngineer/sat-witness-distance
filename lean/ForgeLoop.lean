import ForgeBlocks
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def repeatCode (i : Nat) (P : Listing) : Listing :=
  let z := 1+P.length+1
  [Ins.take (i+4) z z 1] ++ (P.map (relocate 1) ++ [Ins.take 0 0 0 0])

def repeatFee (p : Block) := together ((together (together (Budget.fixed 1) p.paid)
  (Budget.fixed 1)).mul Budget.size) (Budget.fixed 1)

def each (i : Nat) (p : Block) : Block := ⟨repeatCode i p.code,_,repeatFee p⟩

def Laps (d i : Nat) (p : Block) (k : Nat) (x y : Bank) :=
  Runs (repeatCode i p.code) (arena x) ((1+p.bill d+1)*k+1) (arena y)
theorem repeatLen (i : Nat) (P : Listing) : (repeatCode i P).length = 1+P.length+1 := by
  unfold repeatCode
  dsimp only
  rw [lenCat,lenCat,mapLen]
  exact (Nat.add_assoc 1 P.length 1).symm

theorem done (d : Nat) (p : Block) (x : Bank) (a : Bits) (r : Bank) :
    Laps d x.length p 0 (x++((false::a)::r)) (x++(a::r)) := by
  unfold Laps Runs
  rw [repeatLen]
  exact Route.one (Step.take (arena x) (false::a) r (show At (repeatCode x.length p.code)
    0 (.take (arena x).length (1+p.code.length+1) (1+p.code.length+1) 1) from rfl))
#print axioms repeatLen
#print axioms done
end SatReview.Gen.Hist.VM.Forge
