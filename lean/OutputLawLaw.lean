import BoostSATChance
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso
abbrev Response := Bits → Bits
def observe (c : Code) (s : State) (h : Nat) (b : Bits) := (execute c h s b).snd
def score (t : Nat) (p : Event) (g : Response) := countYes t (fun b => p (g b))

structure Law (c : Code) (s : State) (k t : Nat) (f : Response) : Prop where
  counts : ∀ h, k ≤ h → ∀ p : Event, tapes t * score h p (observe c s h) =
    tapes h * score t p f
  empty : ∀ h, k ≤ h → observe c s h [] = f (tally t)
variable {c : Code} {s u : State} {k n t : Nat} {f : Response}

theorem grow (a : OutputLaw.Law c s k t f) (e : k ≤ n) : OutputLaw.Law c s n t f :=
  ⟨fun _ l => a.counts _ (Nat.le_trans e l),fun _ l => a.empty _ (Nat.le_trans e l)⟩

theorem counts (r : Path c s n u) (k : Nat) (p : Event) :
    score (n+k) p (observe c s (n+k)) = tapes n * score k p (observe c u k) := by
  unfold score countYes observe
  rw [coinSplit,Nat.mul_comm (tapes n),← coinConst]
  apply coinEq
  intro x e
  apply coinEq
  intro y _
  dsimp only
  rw [runPath r,(tapeParts x y n e).right]

theorem lead (r : Path c s n u) (a : OutputLaw.Law c u k t f) :
    OutputLaw.Law c s (n+k) t f := by
  constructor
  · intro h l p
    cases Nat.le.dest l with
    | intro v e =>
      rw [← e,Nat.add_assoc,counts r,tapeMul n,rotateProduct (tapes t),
        a.counts _ (Nat.le_add_right _ _),Rank.reassoc]
  intro h l
  cases Nat.le.dest l with
  | intro v e =>
    rw [← e,Nat.add_assoc]
    have q : ([] : Bits).drop n = [] := by cases n <;> rfl
    unfold observe
    rw [runPath r,q]
    exact a.empty _ (Nat.le_add_right _ _)

theorem stop {v : Bool} (h : Fetch c s.pc (.stop v))
    (e : ∀ b : Bits, b.length = t → f b = s.left) : OutputLaw.Law c s 1 t f := by
  constructor
  · intro n l p
    have u (b : Bits) : bit (p (observe c s n b)) = bit (p s.left) := by rw [observe,haltExec h n l]
    unfold score countYes
    rw [coinEq _ _ _ (fun b _ => u b),coinEq t _ _ (fun b q =>
      congrArg (fun x => bit (p x)) (e b q)),coinConst,coinConst,
      rotateProduct,rotateProduct (tapes n),Nat.mul_comm (tapes t)]
  intro n l
  rw [observe,haltExec h _ l,e _ (tallyLen _)]
#print axioms grow
#print axioms counts
#print axioms lead
#print axioms stop
end SatReview.Gen.Hist.VM.OutputLaw
