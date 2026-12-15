import FullMargin
namespace SatReview.Gen.Hist
open Names
variable {n m : Nat}

def padLiteral (l : n ≤ m) (x : Lit n) : Lit m :=
  ⟨⟨x.idx.val,Nat.lt_of_lt_of_le x.idx.isLt l⟩,x.sign⟩
def padSource (l : n ≤ m) (g : CNF n) := g.map (fun c => c.map (padLiteral l))

theorem padWidth (l : n ≤ m) {g : CNF n} (h : Width g) : Width (padSource l g) := by
  induction g with
  | nil => intro c e; cases e
  | cons c cs ih =>
    intro z hz
    unfold padSource at hz
    rw [List.map] at hz
    cases hz with
    | head => rw [mapLen]; exact h c (List.Mem.head _)
    | tail _ e => exact ih (fun _ hc => h _ (List.Mem.tail _ hc)) z e

theorem padAccept (l : n ≤ m) (g : CNF n) (a : Nat → Bool) :
    eval a (padSource l g) = eval a g := by
  have e (c : Clause n) : clauseEval a (c.map (padLiteral l)) = clauseEval a c := by
    induction c with
    | nil => rfl
    | cons x xs ih => rw [List.map,clauseEval,clauseEval,ih]; rfl
  unfold padSource
  induction g with
  | nil => rfl
  | cons c cs ih => rw [List.map,eval,eval,e,ih]

def trimWord (n : Nat) (w : Word m) := restrict n (extend m w)

theorem trimSat {l : n ≤ m} {g : CNF n} {w : Word m} (h : Sat (padSource l g) w) :
    Sat g (trimWord n w) :=
  (finiteSat g _).mpr ((padAccept l g (extend m w)).symm.trans h)

theorem padHas (l : n ≤ m) (g : CNF n) : Has (padSource l g) ↔ Has g := by
  constructor
  · intro h
    cases h with
    | intro w v => exact ⟨_,trimSat v⟩
  · intro h
    cases h with
    | intro w v =>
      exact ⟨_,(finiteSat _ _).mpr ((padAccept l g (extend n w)).trans v)⟩

#print axioms padWidth
#print axioms padAccept
#print axioms trimSat
#print axioms padHas
end SatReview.Gen.Hist
