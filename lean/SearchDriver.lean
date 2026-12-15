import SavedBank
namespace SatReview.Gen.Hist.VM
open Names
def tailCode (p : Nat) (G : Listing) :=
  G.map (relocate p) ++ satCode.map (relocate (p+G.length))

def driverCode (c : Clock) (G : Listing) :=
  let p := (counter c).length
  counter c ++ (sampler.map (relocate p) ++ tailCode (p+7) G)

def proposalStart (k : Nat) (x b : Bits) := drawn 0 x b ([]::[]::zeros k)
def proposalEnd (G : Listing) (x w : Bits) (r : Bank) : Config :=
  ⟨G.length+11,w::x::[]::[]::[]::r⟩

-- A single deterministic listing, with arbitrary scratch registers.
-- Path lengths include all local work and any nested calls.
def Produces (c : Clock) (G : Listing) (k : Nat) (d : Clock) (out : Bits → Bits → Bits) :=
  ∀ x b : Bits, b.length = c.bound x.length → ∃ r,
    Route G (proposalStart k x b) (d.bound x.length) (proposalEnd G x (out x b) r)

theorem mapLen {α β : Type} (f : α → β) (x : List α) : (x.map f).length = x.length := by
  induction x with
  | nil => rfl
  | cons _ x ih => exact congrArg Nat.succ ih

variable {P G : Listing} {p k : Nat} {c d : Clock} {out : Bits → Bits → Bits}

theorem proposalRun (l : Placed P p (tailCode p G)) (a : Produces c G k d out)
    (x b : Bits) (e : b.length = c.bound x.length) :
    Solves P (drawn p x b ([]::[]::zeros k)) (d.bound x.length + allowance x 7) 0
      (fun _ => checkBit x (out x b)) := by
  unfold tailCode at l
  have u := (placedParts l).right
  rw [mapLen] at u
  cases a x b e with
  | intro r h =>
    have m := shiftRoute (P:=P) (p:=p) (placedParts l).left h
    unfold proposalEnd moved at m
    dsimp only at m
    rw [← Nat.add_assoc p] at m
    exact Solves.lead m (shiftSolves (p:=p+G.length) u (savedSolves r (judgeRun x _)))

def driverTime (c d : Clock) (n : Nat) :=
  let t := c.bound n
  counterTime c n + (3*t+(1+(2*t+1+(d.bound n+(16*n+7)))))

theorem driverRun (a : Produces c G k d out) (x : Bits) :
    Solves (driverCode c G) (initial (k+4) x) (driverTime c d x.length) (c.bound x.length)
      (fun b => checkBit x (out x b)) := by
  have l := placed (driverCode c G)
  unfold driverCode at l
  dsimp only at l
  have h := placedParts l
  have j := h.right
  rw [Nat.zero_add] at j
  have u := placedParts j
  exact Solves.lead (counterRun c h.left x ([]::zeros k))
    (sampleRun (p:=(counter c).length) u.left x [] (c.bound x.length) ([]::[]::zeros k)
      _ _ (fun b e => proposalRun u.right a x b e))
#print axioms mapLen
#print axioms proposalRun
#print axioms driverRun
end SatReview.Gen.Hist.VM
