import QueryParse
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
theorem scanListPut {α : Type} (get : Bits → Option (α × Bits))
    (put : α → Bits → Bits) (xs : List α) (k : Nat) (t : Bits)
    (h : xs.length ≤ k) (u : ∀ x, x ∈ xs → ∀ z, get (put x z) = some (x,z)) :
    scanList get k (putList put xs t) = some (xs,t) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons a xs ih =>
    cases k with
    | zero => cases h
    | succ k =>
      have a1 := u a (List.Mem.head _)
      have a2 := ih k (Nat.le_of_succ_le_succ h) (fun x p => u x (List.Mem.tail _ p))
      rw [putList,scanList,a1]
      dsimp only
      rw [a2]

structure SourcePacket where
  extra : Nat
  cnf : CNF (extra+1)

def parse (b : Bits) : Option SourcePacket :=
  match scanNat b with
  | some (n+1,t) =>
    match scanList (scanList (scanLit (n+1)) 3) b.length t with
    | some (g,[]) => some ⟨n,g⟩
    | _ => none
  | _ => none

theorem parseExact {n : Nat} (g : CNF (n+1)) (h : Width g) :
    parse (putCNF g []) = some ⟨n,g⟩ := by
  have a : g.length ≤ (putCNF g []).length := Nat.le_trans (Nat.le_add_left _ _) (inputMinimum g)
  have v := scanListPut (scanList (scanLit (n+1)) 3) (putList putLit) g _ [] a
    (fun c w z => scanListPut _ putLit c 3 z (h _ w) (fun x _ => scanLitPut x))
  unfold parse
  rw [putCNF,scanNatPut]
  dsimp only
  rw [putCNF] at v
  rw [v]
  rfl
#print axioms scanListPut
#print axioms parseExact
end SatReview.Gen.Hist.VM.Query
