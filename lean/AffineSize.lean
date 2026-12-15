import AffineCNF
namespace SatReview.Gen.Hist.Iso
open Names
variable {n m : Nat} {g : CNF m}
theorem prepend {c : Clause m} (w : c.length ≤ 3) (h : Width g) : Width (c::g) := by
  intro d u
  cases u with
  | head => exact w
  | tail _ v => exact h d v

theorem pinWidth (h : Width g) (i : Fin m) (x : Bool) : Width (pin g i x) :=
  prepend (show 1 ≤ 3 from by decide) h

theorem gateWidth (h : Width g) (x p : Fin m) (u : Bool) : Width (gate g x p u) :=
  prepend (Nat.le_refl _) (prepend (Nat.le_refl _) (prepend (Nat.le_refl _)
    (prepend (Nat.le_refl _) (padWidth (Nat.le_succ _) h))))

theorem chainWidth (w : Width g) (k : Nat) (h : k ≤ m) (b : Bits) : Width (chain g k h b) := by
  induction k generalizing b with
  | zero => exact pinWidth (padWidth (Nat.le_succ _) w) _ _
  | succ k ih => exact gateWidth (ih _ _) _ _ _

theorem encodeWidth {f : CNF n} (w : Width f) (j : Nat) (b : Bits) : Width (encode f j b) := by
  induction j generalizing b with
  | zero => exact w
  | succ j ih => exact pinWidth (chainWidth (ih _) _ _ _) _ _

theorem padSize (h : m ≤ n) (f : CNF m) : (padSource h f).length = f.length := by
  unfold padSource
  rw [mapLen]

theorem chainSize (k : Nat) (h : k ≤ m) (b : Bits) :
    (chain g k h b).length = g.length+1+4*k := by
  induction k generalizing b with
  | zero =>
    have p := padSize (Nat.le_succ m) g
    exact congrArg Nat.succ p
  | succ k ih =>
    have p := padSize (Nat.le_succ _) (chain g k (Nat.le_of_succ_le h) (b.drop 1))
    rw [ih] at p
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact congrArg (fun x => x+4) p

def clauses (n c j : Nat) := c+(4*n+2)*j

theorem encodeSize (f : CNF n) (j : Nat) (b : Bits) :
    (encode f j b).length = clauses n f.length j := by
  induction j generalizing b with
  | zero => rfl
  | succ j ih =>
    have p := chainSize (g:=encode f j (b.drop (n+1))) n (grows n j) ((b.take (n+1)).drop 1)
    rw [ih,clauses,Nat.add_assoc (f.length+_),Nat.add_comm 1] at p
    rw [clauses,Nat.mul_succ,← Nat.add_assoc]
    exact congrArg Nat.succ p
#print axioms prepend
#print axioms pinWidth
#print axioms gateWidth
#print axioms chainWidth
#print axioms encodeWidth
#print axioms padSize
#print axioms chainSize
#print axioms encodeSize
end SatReview.Gen.Hist.Iso
