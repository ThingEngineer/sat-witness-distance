import TensorCircuit
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {x y : Axis} {t j : Nat}

theorem busScope (d : Input) : InScope allNames (converted d).next (addressBus d) :=
  reversed (conversionDet (rankScope d).right (rankScope d).left (d.r-1)).run.out

theorem colRep (o : LayoutOK d) (e : d.axes = [(x,y)]) (t : Nat) :
    represents (evenScore d t) (firstAxis d x).value (tensorWidth x)
      (fun j => tensorEntry x j t) := by
  have u := pairSpace o e
  have l : bitsUsed x ≤ (addressBus d).length := by
    rw [busSize]
    exact Nat.le_trans (Nat.le_add_right _ _) u.right
  exact tensorCircuit (busPos d) (taking (busScope d) _) u.left.left
    (Nat.le_of_eq (takeLen _ _ l).symm) (takeCarries (busCarries o t) l)
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).fst

theorem rowRep (o : LayoutOK d) (e : d.axes = [(x,y)]) (t : Nat) :
    represents (evenScore d t) (secondAxis d x y).value (tensorWidth y)
      (fun j => tensorEntry y j (t/2^bitsUsed x)) := by
  have u := pairSpace o e
  have g : bitsUsed x + bitsUsed y ≤ (addressBus d).length := by rw [busSize]; exact u.right
  have l := dropEnough _ g
  have c := firstGrows d x
  exact tensorCircuit (Nat.lt_of_lt_of_le (busPos d) c)
    (raiseScope (taking (dropping (busScope d) _) _) c) u.left.right
    (Nat.le_of_eq (takeLen _ _ l).symm) (takeCarries (dropCarries (busCarries o t) _) l)
    ((scoreSplit e).right.right _ (evalValid o.axis _).right).snd

theorem rawSign {a : Env} {z : Aux} {b : Bool} (h : a 0 = false) (e : active a z = b) :
    av a z = !b := by
  rw [← e]
  unfold active
  rw [root,auxRead,h]
  cases av a z <;> rfl

theorem colEntry (o : LayoutOK d) (e : d.axes = [(x,y)]) (l : j < tensorWidth x) (t : Nat) :
    colBit d x j t = !(tensorEntry x j t) :=
  rawSign (evenRoot o t) ((colRep o e t).right j l)

theorem rowEntry (o : LayoutOK d) (e : d.axes = [(x,y)]) (l : j < tensorWidth y) (t : Nat) :
    rowValAt d x y j t = !(tensorEntry y j (t/2^bitsUsed x)) :=
  rawSign (evenRoot o t) ((rowRep o e t).right j l)

#print axioms busScope
#print axioms colRep
#print axioms rowRep
#print axioms rawSign
#print axioms colEntry
#print axioms rowEntry
end SatReview.Gen.Hist
