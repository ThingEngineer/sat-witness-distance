import NumberedNames
namespace SatReview.Gen.Hist.VM.Numbered
open Names Iso SatReview.Gen.Hist.VM.Tableau SatReview.Gen.Hist.VM.Clauses
abbrev Signed := Key × Bool
def signs : Clauses.Row → List Signed
  | .pin a => [(a,true)]
  | .ban a => [(a,false)]
  | .imply a b => [(a,false),(b,true)]
  | .fire a b c => [(a,false),(b,false),(c,true)]
  | .pick a b c => [(a,true),(b,true),(c,true)]

def raw (v : Signed) (t : Bits) := unary (name v.fst) (v.snd::t)
def chunk (c : Clauses.Row) := putList raw (signs c)
def body (rs : Clauses.Rows) := putList chunk rs []
def encode (rs : Clauses.Rows) := unary ((body rs).length+1) (body rs)

def literal (n : Nat) (v : Signed) : Lit (n+1) :=
  ⟨if h : name v.fst ≤ n then ⟨name v.fst,Nat.succ_le_succ h⟩ else ⟨0,Nat.succ_pos _⟩,v.snd⟩
def clause (n : Nat) (c : Clauses.Row) := (signs c).map (literal n)
def formula (n : Nat) (rs : Clauses.Rows) : CNF (n+1) := rs.map (clause n)

theorem width (n : Nat) (rs : Clauses.Rows) : Width (formula n rs) := by
  induction rs with
  | nil => intro c h; cases h
  | cons v rs ih =>
    intro c h
    unfold formula at h
    rw [List.map] at h
    cases h with
    | head => unfold clause; rw [mapLen]; cases v <;> first | exact (by decide : 1 ≤ 3) | exact (by decide : 2 ≤ 3) | exact Nat.le_refl _
    | tail _ e => exact ih _ e

def within (n : Nat) (vs : List Signed) := ∀ v, v ∈ vs → name v.fst ≤ n
theorem space (vs : List Signed) (t : Bits) (n : Nat)
    (h : (putList raw vs t).length ≤ n) : within n vs ∧ t.length ≤ n := by
  induction vs with
  | nil => exact ⟨(fun v e => by cases e),Nat.le_trans (Nat.le_succ _) h⟩
  | cons v vs ih =>
    rw [putList,List.length_cons,raw,unarySize,List.length_cons] at h
    have a := Nat.le_trans (Nat.le_succ _) h
    have b := Nat.le_trans (Nat.le_add_left _ _) a
    have u := ih (Nat.le_trans (Nat.le_succ _) b)
    refine ⟨?_,u.right⟩
    intro w e
    cases e with
    | head => exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_right _ _) a)
    | tail _ l => exact u.left _ l
#print axioms width
#print axioms space
end SatReview.Gen.Hist.VM.Numbered
