import AffineProgram
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def queryMachine := transducer standalone 8 standaloneClock

theorem exactFuel (x : Bits) :
    fuel queryMachine x = 37588778*(x.length+1)^8 := rfl

theorem queryTotal (x b : Bits) :
    run queryMachine x b = (true,transform x) :=
  convertsProgram converts x b

theorem queryExact {n : Nat} (g : CNF n) (j : Nat) (a b : Bits) (l : j ≤ n)
    (h : a.length ≤ hashBits n (j+1)) :
    run queryMachine (request g j a) b = (true,putCNF (encode g (j+1) a) []) := by
  rw [queryTotal,transformExact g j a l h]

theorem queryMeaning {n : Nat} (g : CNF n) (j : Nat) (a b : Bits) (l : j ≤ n)
    (h : a.length = hashBits n (j+1)) (w : Width g) :
    ∃ f : CNF (vars n (j+1)),
      run queryMachine (request g j a) b = (true,putCNF f []) ∧
      Width f ∧ Fiber n f (surviving g (j+1) a) ∧
      (isolated n (j+1) (Iso.indicator g) a = true → Unique f) :=
  ⟨_,queryExact g j a b l (Nat.le_of_eq h),encodeWidth w _ _,encodeFiber _ _ _,
    fun u => uniqueEncoding u⟩
#print axioms exactFuel
#print axioms queryTotal
#print axioms queryExact
#print axioms queryMeaning
end SatReview.Gen.Hist.VM.Aff
