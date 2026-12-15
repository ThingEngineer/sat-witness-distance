import SurveyVotesLoop
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def input (s : Tape) (r : Bank) := row s (ones s.width) [] (Roster.ticks (2^s.width)::r)
def output (s : Tape) (f : Nat → Bool) (r : Bank) :=
  row s (index s.width 0) (serialize (2^s.width) f) ([]::r)
def fee (a b : Nat) := applyBudget (Forge.price (SurveyVotes.code a b)) spaceCost
def machine (a b : Nat) : Piece := ⟨(SurveyVotes.code a b).code,(fee a b).clock⟩
theorem generate {s : Tape} {a b : Nat} {f : Nat → Bool} (p : Correct s a b f) (r : Bank) :
    Executes (machine a b) (SurveyVotes.input s r) (SurveyVotes.output s f r) := by
  let x := SurveyVotes.input s r
  let u := Flow.mass x
  have w : (ones s.width).length ≤ u := Flow.field (x:=x) (.head _)
  rw [(Direct.fullWord _).left] at w
  have h : Cover s u r := ⟨w,
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))),
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))),
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))),
    Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))),
    packedTail (arena (SurveyVotes.input s [])) r⟩
  have l := Character.marks (k:=2^s.width) (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))
  have j : ([] : Bits).length+2^s.width ≤ u := by rw [List.length_nil,Nat.zero_add]; exact l
  have t := walk p h j (Nat.le_refl _)
  rw [vectorEq,Knowledge.empty,desk,initial] at t
  have v := Forge.Walk.exit (row s (index s.width 0) (serialize (2^s.width) f) []) [] r t
    (Nat.le_trans l (Nat.le_add_left _ _))
  exact v.sound.grow (Nat.le_trans ((SurveyVotes.code a b).paid.covers (space u))
    ((fee a b).covers u))
#print axioms generate
end SatReview.Gen.Hist.VM.SurveyVotes
