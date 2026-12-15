import PruneStep
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
open SatReview.Gen.Hist.VM.SurveyVotes
def unit : Forge.Block := ⟨(Prune.step).code,_,accounts (Prune.step).clock⟩
def code := each 21 (Prune.unit)
variable {s : SurveyVotes.Tape} {u k : Nat} {f : Nat → Bool} {r : Bank} {z : Bits}
theorem scanRanks (p : Prune.Correct s f) (h : Cover s u r) (l : z.length+k ≤ u) (e : k ≤ 2^s.width) :
    Forge.Walk (space u) 21 (Prune.unit) k (desk s k z r)
      (desk s 0 (vector f k z) r) := by
  induction k generalizing z with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have t := p k z (Roster.ticks k::r)
    rw [decIndex _ _ e] at t
    have g : Good (space u) (Prune.unit)
        (row s (Direct.word s.width k) z (Roster.ticks k::r)) (desk s k (f k::z) r) :=
      ⟨Runs.grow t (monotoneClock (Prune.step).clock (SurveyVotes.paid h l))⟩
    have v := once (row s (Direct.word s.width k) z []) (Roster.ticks k) r g
    have x : (f k::z).length+k ≤ u := by rw [List.length_cons,Nat.succ_add]; exact l
    have j := v.append (ih x (Nat.le_of_succ_le e))
    rw [Nat.add_comm 1] at j
    exact j
def fee := applyBudget (Forge.price (Prune.code)) spaceCost
def allRanks : Piece := ⟨(Prune.code).code,(Prune.fee).clock⟩
theorem generate {s : SurveyVotes.Tape} {f : Nat → Bool} (p : Prune.Correct s f) (r : Bank) :
    Executes (Prune.allRanks) (SurveyVotes.input s r) (SurveyVotes.output s f r) := by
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
  have t := Prune.scanRanks p h j (Nat.le_refl _)
  rw [vectorEq,Knowledge.empty,SurveyVotes.desk,SurveyVotes.initial] at t
  have v := Forge.Walk.exit (row s (index s.width 0) (serialize (2^s.width) f) []) [] r t
    (Nat.le_trans l (Nat.le_add_left _ _))
  exact v.sound.grow (Nat.le_trans ((Prune.code).paid.covers (SurveyVotes.space u))
    ((Prune.fee).covers u))

#print axioms scanRanks
#print axioms generate
end SatReview.Gen.Hist.VM.Prune
