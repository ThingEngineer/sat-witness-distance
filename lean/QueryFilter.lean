import QueryIndex
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat}
def indexed : CNF n → CNF n × Trie n
  | [] => ([],.empty)
  | a::g =>
    let p := indexed g
    if duplicateOf a (bucket (path a) p.snd) then p
    else (a::p.fst,insert a (path a) p.snd)

theorem indexedLaw (g : CNF n) :
    (indexed g).fst = keepLast g ∧ Indexes (indexed g).snd (keepLast g) := by
  induction g with
  | nil => exact ⟨rfl,noEntries⟩
  | cons a g ih =>
    rw [indexed,keepLast]
    dsimp only
    rw [queryLaw ih.right]
    cases e : duplicateOf a (keepLast g) with
    | true => rw [if_pos rfl,if_pos rfl]; exact ih
    | false =>
      rw [if_neg (by decide : ¬ false = true),if_neg (by decide : ¬ false = true)]
      exact ⟨congrArg (List.cons a) ih.left, added ih.right a⟩

def reduced (d : Input) := (indexed (formula d)).fst
theorem reducedExact (d : Input) : reduced d = classQuery d := (indexedLaw (formula d)).left

def efficient (d : Input) := compactRows (reduced d)
theorem efficientExact (d : Input) : efficient d = compact d :=
  congrArg compactRows (reducedExact d)
#print axioms indexedLaw
#print axioms reducedExact
#print axioms efficientExact
end SatReview.Gen.Hist.VM.Query
