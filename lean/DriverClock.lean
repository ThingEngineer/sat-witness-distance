import SearchDriver
namespace SatReview.Gen.Hist.VM
open Names
open Iso Iso.Budget

def counterBudget (c : Clock) : Budget (counterTime c) :=
  let s := Budget.size
  let t := clockBudget c
  let cp := ((fixed 1).add (((fixed 3).mul s).add (fixed 2))).add (((fixed 2).mul s).add (fixed 1))
  let mul := ((cp.mul t).add (fixed 1)).add (((fixed 2).mul (t.mul (s.add (fixed 1)))).add (fixed 1))
  (fixed c.factor).add (mul.mul (fixed c.power))

def driverBudget (c d : Clock) : Budget (driverTime c d) :=
  let t := clockBudget c
  let finalCheck := ((fixed 16).mul Budget.size).add (fixed 7)
  let last := (clockBudget d).add finalCheck
  let restore := (((fixed 2).mul t).add (fixed 1)).add last
  (counterBudget c).add (((fixed 3).mul t).add ((fixed 1).add restore))

def driverMachine (c : Clock) (G : Listing) (k : Nat) (d : Clock) :=
  machine (driverCode c G) (k+4) (driverBudget c d).clock

variable {G : Listing} {k : Nat} {c d : Clock} {out : Bits → Bits → Bits}

theorem driverLaw (a : Produces c G k d out) (x : Bits) :
    let m := driverMachine c G k d
    Law m.code ⟨0,x,[]⟩ (fuel m x) (c.bound x.length) (fun b => checkBit x (out x b)) :=
  machineLaw (driverBudget c d).clock ((driverRun a x).weaken ((driverBudget c d).covers _))

theorem driverSound (a : Produces c G k d out) (x b : Bits)
    (h : accepts (driverMachine c G k d) x b) : satLanguage x := by
  cases transferWitness (m:=driverMachine c G k d) (x:=x) (driverLaw a x) h with
  | intro t v => exact verifierSound x (out x t) [] v.right

theorem driverRate (a : Produces c G k d out) (x : Bits) {i j : Nat}
    (h : AtLeast i j (c.bound x.length) (fun r => checkBit x (out x r) = true)) :
    let m := driverMachine c G k d
    AtLeast i j (fuel m x) (accepts m x) :=
  transferRate (m:=driverMachine c G k d) (x:=x) (driverLaw a x) h
#print axioms driverLaw
#print axioms driverSound
#print axioms driverRate
end SatReview.Gen.Hist.VM
