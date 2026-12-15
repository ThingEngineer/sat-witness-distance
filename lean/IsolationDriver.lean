import DriverProbability
namespace SatReview.Gen.Hist.VM
open Names
open Iso
-- Only the deterministic producer remains as an implementation premise here.
-- On a miss the proposal can be arbitrary. Even malformed inputs must return.
def Implements (q : Chance) (m : Program) (G : Listing) (k : Nat) (d : Clock)
    (out : Bits → Bits → Bits) :=
  Produces (tapeClock q m) G k d out ∧
  ∀ n (g : CNF n), Width g → ∀ b : Bits, b.length = (solveWith q m g).cost →
    ∀ z, (solveWith q m g).run b = some z → out (putCNF g []) b = serialize n (extend n z)

variable {q : Chance} {m : Program} {G : Listing} {k : Nat} {d : Clock} {out : Bits → Bits → Bits}

theorem proposalCount (a : Implements q m G k d out) (ok : trusted q m)
    (x : Bits) (s : satLanguage x) :
    let t := (tapeClock q m).bound x.length
    numerator*tapes t ≤ denominator*countYes t (fun b => checkBit x (out x b)) := by
  cases s with
  | intro n u =>
    cases u with
    | intro g z =>
      rw [z.left]
      have w := z.right.left
      have l := paddingFraction (r:=search q m g) (tapeBound q m g)
        (highRate (r:=search q m g) (searchFailure ok w z.right.right))
      apply Nat.le_trans l
      apply Nat.mul_le_mul_left
      apply liftHit
      intro b e v h
      rw [a.right n g w b e v h]
      exact (onAssignment g v []).mpr ⟨w,paddedSafe (searchSafe q m g) _ b v h⟩

theorem isolationMachine (a : Implements q m G k d out) (ok : trusted q m) :
    let M := driverMachine (tapeClock q m) G k d
    (∀ x b, accepts M x b → satLanguage x) ∧
    (∀ x, satLanguage x → AtLeast numerator denominator (fuel M x) (accepts M x)) ∧
    InRP satLanguage := by
  refine ⟨driverSound a.left,?_,driverMachine (tapeClock q m) G k d,?_⟩
  · intro x s
    exact driverRate a.left x ⟨_,tallyBits _ _,proposalCount a ok x s⟩
  · intro x
    exact ⟨fun s => driverRate a.left x ⟨_,tallyBits _ _,halfRate (proposalCount a ok x s)⟩,
      fun b _ h => driverSound a.left x b h⟩

def SearchImplementation (q : Chance) := ∀ m, uniqueCorrect m q →
  ∃ G k d out, Implements q m G k d out

theorem randomizedRuntime {q : Chance} (h : Randomized (uniqueOn restricted3) q)
    (impl : SearchImplementation q) : InRP satLanguage := by
  cases Walsh.uniformRecovery h with
  | intro m u =>
    cases impl m u.left with
    | intro G a =>
      cases a with
      | intro k a =>
        cases a with
        | intro d a =>
          cases a with
          | intro out l => exact (isolationMachine l u.right).right.right
#print axioms proposalCount
#print axioms isolationMachine
#print axioms randomizedRuntime
end SatReview.Gen.Hist.VM
