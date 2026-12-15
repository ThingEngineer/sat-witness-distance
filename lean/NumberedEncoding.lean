import NumberedBody
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
variable {n : Nat}
theorem index (v : Signed) (h : name v.fst ≤ n) : (literal n v).idx.val = name v.fst := by
  unfold literal
  dsimp only
  rw [dif_pos h]

theorem packClause (vs : List Signed) (l : within n vs) (t : Bits) :
    putList putLit (vs.map (literal n)) t = putList raw vs t := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [List.map,putList,putList,ih (fun v e => l v (.tail _ e)),putLit,index x (l x (.head _))]
    rfl

theorem room (v : Clauses.Row) (rs : Clauses.Rows) (l : (body (v::rs)).length ≤ n) :
    within n (signs v) ∧ (body rs).length ≤ n :=
  space (signs v) (body rs) n (Nat.le_trans (Nat.le_succ _) l)

theorem packed (rs : Clauses.Rows) (l : (body rs).length ≤ n) :
    putList (putList putLit) (formula n rs) [] = body rs := by
  induction rs with
  | nil => rfl
  | cons x rs ih =>
    have h := room x rs l
    have u : formula n (x::rs) = clause n x::formula n rs := rfl
    rw [u,putList,ih h.right,clause,packClause _ h.left]
    rfl

theorem coded (rs : Clauses.Rows) : encode rs = putCNF (formula (body rs).length rs) [] := by
  rw [encode,putCNF,packed rs (Nat.le_refl _)]
#print axioms index
#print axioms packClause
#print axioms room
#print axioms packed
#print axioms coded
end SatReview.Gen.Hist.VM.Numbered
