import KeepLast
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {g : CNF n} {c b : Clause n}

theorem sameUses (h : SameSigned c b) {i : Fin n} (u : Uses i c) : Uses i b := by
  cases u with
  | intro l v => exact ⟨l,(h l).mp v.left,v.right⟩

theorem restoreLinks {d : Option (Fin n)} {P : Fin n → Prop} (h : respects d P (keepLast g)) :
    respects d P g := by
  intro x hx i j a b
  cases lastCovers g x hx with
  | intro y t => exact h y t.left i j (sameUses t.right a) (sameUses t.right b)

theorem signedImp (h : SameSigned c b) (a : Env) (u : clauseEval a b = true) :
    clauseEval a c = true := by
  let p := fun l : Lit n => a l.idx.val == l.sign
  have test (t : Clause n) : clauseEval a t = anyYes p t := by
    induction t with
    | nil => rfl
    | cons l ls ih => rw [clauseEval,anyYes,ih]
  rw [test] at u
  rw [test]
  cases (anyLaw p b).mp u with
  | intro l v => exact (anyLaw p c).mpr ⟨l,(h l).mpr v.left,v.right⟩

theorem allClauses (a : Env) (f : CNF n) :
    Accept f a ↔ ∀ x, x ∈ f → clauseEval a x = true := by
  have check : eval a f = allYes (clauseEval a) f := by
    induction f with
    | nil => rfl
    | cons l ls ih => rw [eval,allYes,ih]
  rw [Accept,check]
  exact allLaw _ _

theorem sameSolutions (f : CNF n) (v : Word n) : Sat (keepLast f) v ↔ Sat f v := by
  apply Iff.trans (allClauses _ _)
  apply Iff.trans _ (allClauses _ _).symm
  constructor
  · intro h x hx
    cases lastCovers f x hx with
    | intro y u => exact signedImp u.right _ (h y u.left)
  · exact fun h x hx => h x (lastSubset f x hx)

theorem sameHas (f : CNF n) : Has (keepLast f) ↔ Has f := by
  constructor
  · intro h
    cases h with
    | intro v p => exact ⟨v,(sameSolutions _ _).mp p⟩
  · intro h
    cases h with
    | intro v p => exact ⟨v,(sameSolutions _ _).mpr p⟩

theorem sameClose (r : Radius) (f : CNF n) (z : Word n) :
    Close r (keepLast f) z ↔ Close r f z := by
  constructor
  · intro h
    cases h with
    | intro v p => exact ⟨v,(sameSolutions _ _).mp p.left,p.right⟩
  · intro h
    cases h with
    | intro v p => exact ⟨v,(sameSolutions _ _).mpr p.left,p.right⟩
#print axioms sameUses
#print axioms restoreLinks
#print axioms signedImp
#print axioms allClauses
#print axioms sameSolutions
#print axioms sameHas
#print axioms sameClose
end SatReview.Gen.Hist
