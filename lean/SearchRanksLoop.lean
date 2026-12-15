import SearchRanksSpace
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n w i k u : Nat} (g : CNF n) {ms : List MapData} {r : Bank}
theorem walk (h : Width g) (c : Chain w ms k (2^n)) (f : Fits g w ms k r u)
    (j : Nat) (a : i+j = k) :
    Forge.Walk (space u) 20 SearchRanks.unit i (desk g w ms 0 0 (Roster.ticks k::r))
      (desk g w ms i i (Roster.ticks j::r)) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add] at a
    rw [a]
    exact Forge.Walk.nil _ _ _ _
  | succ i ih =>
    have p : i < k := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_self (i+j)) ((Nat.succ_add i j).symm.trans a))
    have t : j ≤ k := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq a)
    have l := Nat.le_of_lt p
    have b := one g h c p j r (SearchRanks.room f l t)
      (Nat.le_trans l (Nat.le_trans (Rounds.count k r f.rest) (lower _)))
    rw [Nat.succ_add] at a
    exact (ih (j+1) a).append b
def input (g : CNF n) (w : Nat) (ms : List MapData) (k : Nat) (r : Bank) :=
  desk g w ms 0 0 (Roster.ticks k::r)
def output (g : CNF n) (w : Nat) (ms : List MapData) (k : Nat) (r : Bank) :=
  desk g w ms k k ([]::r)
def fee := applyBudget (Forge.price SearchRanks.code) price
def machine : Piece := ⟨SearchRanks.code.code,fee.clock⟩
theorem runSearch (h : Width g) (c : Chain w ms k (2^n)) (r : Bank) :
    Executes machine (SearchRanks.input g w ms k r) (SearchRanks.output g w ms k r) := by
  let x := SearchRanks.input g w ms k r
  let d := Flow.mass x
  have f : Fits g w ms k r d :=
    ⟨Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))),
      Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))),
      Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))),
      Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))),
      packedTail (arena (desk g w ms 0 0 [])) _⟩
  have a := walk g h c f 0 (Nat.add_zero k)
  have b := Forge.Walk.exit (desk g w ms k k []) [] r a
    (Nat.le_trans (Rounds.count k r f.rest) (lower d))
  exact b.sound.grow (Nat.le_trans (SearchRanks.code.paid.covers _) (fee.covers d))
#print axioms walk
#print axioms runSearch
end SatReview.Gen.Hist.VM.SearchRanks
