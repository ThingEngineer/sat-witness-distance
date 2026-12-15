import PolynomialBudget
namespace SatReview.Gen.Hist.Iso
open Names
open Walsh Budget
variable {f g : Nat → Nat}
def rowPolynomial (d : Budget f) : Budget (fun s => rowCap (f s)) :=
  (fixed 4).mul (d.add (fixed 1)).cube

def axisPolynomial (d : Budget f) : Budget (fun s => axisCap (f s)) :=
  let r := rowPolynomial d
  (d.add ((((fixed 7).mul r).add ((fixed 2).mul d)).mul r)).add
    ((fixed 0).add ((fixed 28).mul d))

def pairPolynomial (d : Budget f) : Budget (fun s => pairCap (f s)) :=
  let a := axisPolynomial d
  a.add (a.add ((fixed 6).mul d.sq))

def periodPolynomial (d : Budget f) (L : Nat) : Budget (fun s => periodCap (f s) L) :=
  ((rowPolynomial d).sq.power (square L)).mul (fixed 2)

def sourcePolynomial (q : Chance) (n : Budget f) (c : Budget g) :
    Budget (fun s => sourceCap q (f s) (g s)) :=
  let w := n.add (fixed 2)
  let d := (w.add c).power 8
  let p := periodPolynomial d (sideLength q)
  let r := n.mul (fixed (roundsFactor q + roundsFactor q))
  let B := fixed (square (sideLength q))
  let a := (pairPolynomial d).mul B
  w.add (p.add (c.add (p.add (r.add (a.add (d.sq.mul B))))))

def maximumScale (q : Chance) : Budget (fun s => sourceCap q (maxVars s) (maxClauses s s)) :=
  let z := Budget.size
  let l := z.add (fixed 1)
  sourcePolynomial q (z.add l.sq) (z.add ((((fixed 4).mul z).add (fixed 2)).mul l))

def tapePolynomial (q : Chance) (m : Program) : Budget (tapeCap q m) :=
  let r := (fixed (stageFactor q m)).mul ((maximumScale q).power (1+stagePower m))
  let l := Budget.size.add (fixed 1)
  ((l.sq.add r).mul l).mul (fixed 16)

theorem tapeBound (q : Chance) (m : Program) {n : Nat} (g : CNF n) :
    (search q m g).cost ≤ (tapePolynomial q m).clock.bound (putCNF g []).length :=
  Nat.le_trans (searchCost q m g) ((tapePolynomial q m).covers _)
#print axioms tapeBound
end SatReview.Gen.Hist.Iso
