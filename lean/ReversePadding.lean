import ReverseEvent
namespace SatReview.Gen.Hist.VM.Reverse
open Names Iso Aff
open BoostSAT
def response (m : Program) (d : Nat) {n : Nat} (g : CNF n) (b : Bits) :=
  (BoostSAT.recover m d g b).answer

def Provides (m : Program) (d : Nat) :=
  ∃ (P : Listing) (k : Nat) (c : Clock), ∀ n (g : CNF n), Width g →
    OutputLaw.Client (BoostSAT.fee m d).clock c P k (putCNF g []) (response m d g)
def Uniform := ∀ m d, Provides m d

theorem nested (i j : Nat) (l : i ≤ j) (b : Bits) : (b.take j).take i = b.take i := by
  induction i generalizing j b with
  | zero => rfl
  | succ i ih =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero _ l)
    | succ j =>
      cases b with
      | nil => rfl
      | cons x b => exact congrArg (List.cons x) (ih j (Nat.le_of_succ_le_succ l) b)

theorem truncate (m : Program) (d : Nat) {n : Nat} (g : CNF n) (b : Bits) :
    success m d g (b.take (supply m d (putCNF g []).length)) = success m d g b := by
  unfold success BoostSAT.recover
  dsimp only
  rw [supply,nested _ _ (Nat.mul_le_mul_right _ (declaredBound g []))]

theorem padded (m : Program) (h : rp m) (d : Nat) {n : Nat} (g : CNF n)
    (w : Width g) (a : Has g) :
    let t := (BoostSAT.fee m d).clock.bound (putCNF g []).length
    (2^n*d)*failures t (success m d g) ≤ tapes t := by
  let L := (putCNF g []).length
  let t := (BoostSAT.fee m d).clock.bound L
  have e := padRisk ((BoostSAT.fee m d).covers L) (fun b => !success m d g b) (chance m h d g w a)
  have p := coinEq t (fun b => bit (!success m d g (b.take (supply m d L))))
    (fun b => bit (!success m d g b)) (by intro b _; dsimp only; rw [truncate])
  rw [p] at e
  exact e
#print axioms nested
#print axioms truncate
#print axioms padded
end SatReview.Gen.Hist.VM.Reverse
