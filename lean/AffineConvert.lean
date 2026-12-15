import AffineEnvelope
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
def standalone := connect (connect (connect readCode sliceBlock) generator) outCode

def transform (x : Bits) :=
  assembled (source x) ((randomBlock x).take (lengthFor (source x) (leading x))) (leading x+1)

theorem transformExact {n : Nat} (g : CNF n) (j : Nat) (a : Bits) (l : j ≤ n)
    (h : a.length ≤ hashBits n (j+1)) :
    transform (request g j a) = putCNF (encode g (j+1) a) [] := by
  have p := parseRequest g j a l
  have s (u : Bits) (k : Nat) (e : u.length ≤ k) : u.take k = u := by
    induction u generalizing k with
    | nil => cases k <;> rfl
    | cons b u ih =>
      cases k with
      | zero => cases e
      | succ k => exact congrArg (List.cons b) (ih k (Nat.le_of_succ_le_succ e))
  have z : lengthFor (putCNF g []) j = hashBits n (j+1) := by
    rw [lengthFor,putCNF,leadingUnary,hashLength]
  rw [transform,p.left,p.right.left,p.right.right,z,s _ _ h,assembledExact]

theorem standaloneRun (x : Bits) :
    Runs standalone (x::zeros 8) (standaloneClock.bound x.length) (transform x::zeros 8) := by
  let s := source x
  let j := leading x
  let a := (randomBlock x).take (lengthFor s j)
  let b := (randomBlock x).drop (lengthFor s j)
  have r := readBounds x
  have l := r.left
  have d := r.right.left
  have u : Runs sliceBlock (sliceStart s (randomBlock x) j (zeros 3)).data
      (sliceTime s.length) (sliced 20 s a b j (zeros 3)).data :=
    sliceRun s (randomBlock x) j l (zeros 3)
  have i := ((readRun x).thenRun u).grow (frontBound d)
  have e := takeAtMost (randomBlock x) (lengthFor s j)
  have w : Runs generator (sliced 20 s a b j (zeros 3)).data (queryClock.bound x.length)
      (sliced 0 s (transform x) b j (zeros 3)).data :=
    (generatorTimed s a b j [] l e).weaken (monotoneClock _ d)
  have t := Nat.le_trans (queryBounds l e).left (monotoneClock _ d)
  have h := Nat.le_trans (dropAtMost (randomBlock x) (lengthFor s j)) r.right.right.right
  have o := exportRun s (transform x) b j x.length d t h (leadingLe x)
  have f : PolyAt (x.length+1) 52 2 (frontClock.bound x.length) := Nat.le_refl _
  have g : PolyAt (x.length+1) 903 4 (queryClock.bound x.length) := Nat.le_refl _
  have v : PolyAt (x.length+1) 1208 4 (exportClock.bound x.length) := Nat.le_refl _
  exact ((i.thenRun w).thenRun o).grow
    (atPlus (atPlus (atDegree (Nat.succ_pos _) f (show 2 ≤ 4 by decide)) g) v)

theorem converts : Converts standalone 8 standaloneClock transform :=
  fun x => ⟨zeros 5,standaloneRun x⟩
#print axioms transformExact
#print axioms standaloneRun
#print axioms converts
end SatReview.Gen.Hist.VM.Aff
