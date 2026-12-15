import ForgeWords
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def gate (f : Bool → Bool → Bool) :=
  fork 0 (fun b => fork 0 (fun a => put 0 (f a b)))
def apply2 (f : Bool → Bool → Bool) (p q : Block) := p ;; q ;; gate f
def ChecksBit (d : Nat) (p : Block) (r : Bank) (v : Bool) :=
  ∀ t : Bits, Good d p (t::r) ((v::t)::r)

variable {d i j n : Nat} {p q : Block} {r : Bank} {u v : Bool}

theorem gateRun (f : Bool → Bool → Bool) (d : Nat) (u v : Bool) (t : Bits) (r : Bank) :
    Good d (gate f) ((v::u::t)::r) ((f u v::t)::r) :=
  chooseBit [] (u::t) r v (fun b => fork 0 (fun a => put 0 (f a b)))
    (chooseBit [] t r u (fun a => put 0 (f a v)) (write d [] t r _))

theorem pairRun (f : Bool → Bool → Bool) (a : ChecksBit d p r u) (b : ChecksBit d q r v) :
    ChecksBit d (apply2 f p q) r (f u v) :=
  fun t => (a t).next ((b (u::t)).next (gateRun f d u v t r))

theorem constRun (d : Nat) (r : Bank) (b : Bool) : ChecksBit d (put 0 b) r b :=
  fun t => write d [] t r b

theorem compareAt {F : Bits → Bits → Bank} (h : PairAt i j F)
    (a b : Lit n) (l : n ≤ d) :
    ChecksBit d (two (i+1) (j+1)) (F (signed a) (signed b)) (equalLit a b) := by
  intro t
  rw [← litWitness]
  exact testAt h _ _ t (litBound l a) (litBound l b)
#print axioms gateRun
#print axioms pairRun
#print axioms constRun
#print axioms compareAt
end SatReview.Gen.Hist.VM.Forge
