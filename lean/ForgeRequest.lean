import ForgeOnlineCost
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
-- Specification for the upstream producer. It does not call efficient, formula or compact.
def request (q : Chance) (m : Program) (y code : Bits) : Option Input :=
  if Selector.choose (Walsh.sideLength q) y then
    match decodeHistory code with
    | none => none
    | some v =>
      let period := 2^addr (params q m) y
      if period + period ≤ v.snd then
        match Query.parse y with
        | none => none
        | some f => some (atStage (instanceAt q f.cnf) v)
      else none
  else none

theorem sameRequest (q : Chance) (m : Program) (y code : Bits) :
    Option.map efficient (request q m y code) = rowsFor q m y code := by
  unfold request rowsFor
  cases Selector.choose (Walsh.sideLength q) y with
  | false => rfl
  | true =>
    rw [if_pos rfl,if_pos rfl]
    cases decodeHistory code with
    | none => rfl
    | some v =>
      dsimp only
      let k := 2^addr (params q m) y
      cases Nat.decLe (k+k) v.snd with
      | isFalse t => rw [if_neg t,if_neg t]; rfl
      | isTrue t =>
        rw [if_pos t,if_pos t]
        unfold compactFrom
        cases Query.parse y <;> rfl

theorem activeRequest {n : Nat} (g : CNF (n+1)) (w : Width g) (q : Chance) (m : Program)
    (l : fitsAddress q g) (v : HistoryState) (u : threshold (instanceAt q g) ≤ v.snd) :
    request q m (putCNF g []) (historyBits v) =
      some (atStage (instanceAt q g) v) := by
  rw [request,chooseExact,voteYes _ _ _ l,if_pos rfl,roundtrip]
  dsimp only
  unfold threshold at u
  rw [addressExact,if_pos u,parseExact g w]
#print axioms sameRequest
#print axioms activeRequest
end SatReview.Gen.Hist.VM.Forge
