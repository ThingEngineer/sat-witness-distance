import MachineRoute
namespace SatReview.Gen.Hist.VM
open Names
abbrev Event := Bits → Bool
def countYes (t : Nat) (f : Event) := coinTotal t (fun b => bit (f b))
def outcome (c : Code) (s : State) (h : Nat) (b : Bits) := (execute c h s b).fst

structure Law (c : Code) (s : State) (k t : Nat) (f : Event) : Prop where
  counts : ∀ h, k ≤ h → tapes t * countYes h (outcome c s h) = tapes h * countYes t f
  image : ∀ h, k ≤ h → ∀ b, ∃ a : Bits, a.length = t ∧ outcome c s h b = f a
  stable : ∀ h, k ≤ h → ∀ b w, execute c (h+w) s b = execute c h s b

variable {c : Code} {s u : State} {k n t : Nat} {f : Event}

theorem lawGrow (a : Law c s k t f) (e : k ≤ n) : Law c s n t f :=
  ⟨fun _ l => a.counts _ (Nat.le_trans e l),fun _ l => a.image _ (Nat.le_trans e l),
    fun _ l => a.stable _ (Nat.le_trans e l)⟩

theorem pathCounts (r : Path c s n u) (k : Nat) :
    countYes (n+k) (outcome c s (n+k)) = tapes n * countYes k (outcome c u k) := by
  unfold countYes outcome
  rw [coinSplit,Nat.mul_comm (tapes n),← coinConst]
  apply coinEq
  intro x e
  apply coinEq
  intro y _
  dsimp only
  rw [runPath r,(tapeParts x y n e).right]

theorem lawPath (r : Path c s n u) (a : Law c u k t f) : Law c s (n+k) t f := by
  constructor
  · intro h l
    cases Nat.le.dest l with
    | intro v e =>
      rw [← e,Nat.add_assoc,pathCounts r,tapeMul n,rotateProduct (tapes t),
        a.counts _ (Nat.le_add_right _ _),Rank.reassoc]
  · intro h l b
    cases Nat.le.dest l with
    | intro v e =>
      rw [← e,Nat.add_assoc]
      unfold outcome
      rw [runPath r]
      exact a.image _ (Nat.le_add_right k v) _
  · intro h l b w
    cases Nat.le.dest l with
    | intro v e =>
      rw [← e,Nat.add_assoc n k,Nat.add_assoc n (k+v),runPath r,runPath r,
        a.stable _ (Nat.le_add_right k v)]
#print axioms lawGrow
#print axioms pathCounts
#print axioms lawPath
end SatReview.Gen.Hist.VM
