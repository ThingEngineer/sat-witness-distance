import ForgeLogic
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def tripleTest (f : Bool → Bool → Bool) (last : Bool) (p q s : Block) :=
  apply2 f p (apply2 f q (apply2 f s (put 0 last)))

theorem checkThree {d : Nat} {p q s : Block} {r : Bank} {a b c : Bool}
    (f : Bool → Bool → Bool) (z : Bool) (u : ChecksBit d p r a) (v : ChecksBit d q r b)
    (w : ChecksBit d s r c) :
    ChecksBit d (tripleTest f z p q s) r (f a (f b (f c z))) :=
  pairRun f u (pairRun f v (pairRun f w (constRun d r z)))

def seek (i j : Nat) := tripleTest or false (two i j) (two i (j+1)) (two i (j+2))
def subset (i j : Nat) :=
  tripleTest and true (seek i j) (seek (i+1) j) (seek (i+2) j)
def matchBoth := apply2 and (subset 1 4) (subset 4 1)
#print axioms checkThree
end SatReview.Gen.Hist.VM.Forge
