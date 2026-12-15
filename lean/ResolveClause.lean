import ResolveGates
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n : Nat}
def clause (cl : Clause n) := cl.map (fun x => (x.idx.val,x.sign))
def rowLog (p : Constants) (xs : Bus) (cl : List (Nat × Bool)) (c : Wire) :
    Logged (clauseStep p xs cl c) := by
  unfold clauseStep
  exact seqLog (logicLog _ _ _) (fun _ => seqLog (logicLog _ _ _) (fun _ => logicLog _ _ _))

theorem rowInfo (p : Constants) (xs : Bus) (cl : List (Nat × Bool)) (c : Wire) (i : Nat) :
    (clauseStep p xs cl c i).next = i+3 ∧
      (clauseStep p xs cl c i).value = plain (i+2) := ⟨rfl,rfl⟩

theorem rowEq (p : Constants) (xs : Bus) (cl : Clause n) (c : Wire) (i : Nat) :
    (rowLog p xs (clause cl) c i).gates =
    gates (first xs p.zero cl) (second xs p.zero cl) (third xs p.zero cl) c i := by
  cases cl with
  | nil => rfl
  | cons _ ls =>
    cases ls with
    | nil => rfl
    | cons _ vs =>
      cases vs <;> rfl

def stepCode := scan ;; write3
theorem clauseOk {d : Nat} {xs : Bus} (h : Room d n xs)
    (p : Constants) (c : Wire) (i : Nat) (cl : Clause n) (g s : Bits) (r : Bank)
    (b : short d p.zero) (pos : p.zero.pos = true) (l : cl.length ≤ 3)
    (hc : Trial.Fits d c) (hi : K (i+3) ≤ d) :
    Good d stepCode
      (readIn g (valKey i) (digitsOf c) p.zero xs (putList putLit cl s) r)
      (readIn (tape (rowLog p xs (clause cl) c i).gates g) (valKey (i+3))
        (valKey (i+2)) p.zero xs s r) := by
  have a := scanOk h g (valKey i) (digitsOf c) p.zero cl s r b pos l
  have w := shortAll h p.zero cl b
  rw [rowEq]
  exact a.next (writeOk i g s p.zero xs _ _ _ c r w.left w.right.left w.right.right hc hi)
#print axioms rowInfo
#print axioms rowEq
#print axioms clauseOk
end SatReview.Gen.Hist.VM.Resolve
