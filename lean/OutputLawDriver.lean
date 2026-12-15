import OutputLawSample
namespace SatReview.Gen.Hist.VM.OutputLaw
open Names Iso Aff
def listing (c : Clock) (P : Listing) :=
  let p := (VM.counter c).length
  VM.counter c ++ (sampler.map (relocate p) ++ P.map (relocate (p+7)))

def cost (c d : Clock) :=
  let u := clockBudget c
  let one := Budget.fixed 1
  let back := (((Budget.fixed 2).mul u).add one).add (clockBudget d)
  (counterBudget c).add (((Budget.fixed 3).mul u).add (one.add back))

def Input (x b : Bits) (k : Nat) := x::[]::b::[]::VM.zeros k
def Client (c d : Clock) (P : Listing) (k : Nat) (x : Bits) (f : Response) :=
  ∀ b : Bits, b.length = c.bound x.length → ∃ r, Runs P (Input x b k) (d.bound x.length) (f b::r)

variable {c d : Clock} {P : Listing} {k : Nat} {x : Bits} {f : Response}
theorem exit (c : Clock) (P : Listing) :
    (listing c P).length = (VM.counter c).length+7+P.length := by
  unfold listing
  dsimp only
  rw [lenCat,lenCat,mapLen,mapLen,Nat.add_assoc]
  rfl

theorem tree (a : Client c d P k x f) :
    Tree (listing c P) (initial (k+3) x) ((cost c d).clock.bound x.length) (c.bound x.length) f := by
  have l := placed (listing c P)
  unfold listing at l
  dsimp only at l
  have h := placedParts l
  have v := h.right
  rw [Nat.zero_add] at v
  have p := placedParts v
  have u := counterRun c h.left x (VM.zeros k)
  apply Tree.weaken _ ((cost c d).covers _)
  apply Tree.lead u
  apply sample (p:=(VM.counter c).length) p.left x [] (c.bound x.length) ([]::VM.zeros k)
    (d.bound x.length)
  intro b e
  cases a b e with
  | intro r t =>
    have w := Runs.atPC (p:=(VM.counter c).length+7) t p.right
    rw [← exit c P] at w
    exact Tree.lead w (Tree.done (fun _ _ => rfl))

def driver (c d : Clock) (P : Listing) (k : Nat) :=
  transducer (listing c P) (k+3) (cost c d).clock
theorem law (a : Client c d P k x f) :
    OutputLaw.Law (driver c d P k).code ⟨0,x,[]⟩ (fuel (driver c d P k) x) (c.bound x.length) f :=
  OutputLaw.machine (d:=(cost c d).clock) (tree a)
#print axioms exit
#print axioms tree
#print axioms law
end SatReview.Gen.Hist.VM.OutputLaw
