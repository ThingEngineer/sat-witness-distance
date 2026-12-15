import CharacterStart
namespace SatReview.Gen.Hist.VM.Character
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def encoded (k : Nat) (as : List Nat) :=
  Character.tail k as 0 (List.range (2^k))
def output (k : Nat) (as : List Nat) (r : Bank) :=
  []::[]::[]::[]::[]::[]::Character.codes k as::encoded k as::[]::r
def allCode := Character.setup ;; each 8 Character.emit ;; wipe 4
def writer : Piece := ⟨allCode.code,Forge.price allCode⟩
theorem marks {d k : Nat} (h : (Roster.ticks k).length ≤ d) : k ≤ d := by
  rw [Roster.ticks,markersLen] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h
theorem complete (k : Nat) (as : List Nat) (r : Bank) :
    Executes writer (Character.input k as r) (Character.output k as r) := by
  let x := Character.input k as r
  let d := Flow.mass x
  have l : k ≤ d := marks (Flow.field (x:=x) (.tail _ (.tail _ (.tail _ (.head _)))))
  have q : (Character.codes k as).length ≤ d := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have t : (Roster.ticks (2^k)).length ≤ d := by
    apply Flow.field (x:=x)
    repeat first | exact List.Mem.head _ | apply List.Mem.tail
  have h := Character.loop as (2^k) [] r l q (Nat.le_refl _)
  have b := Forge.Walk.exit (front k as 0 (List.range (2^k))) [] r h (marks t)
  have e : (pointer k 0).length ≤ d := by
    rw [pointer,decLen,Direct.word,serializeLength]
    exact l
  apply Flow.charge (p:=allCode)
  exact (Character.prepare as r l).next (b.next (clearAt [[],[],[],[]] (pointer k 0)
    ([]::Character.codes k as::encoded k as::[]::r) e))
theorem target (k d : Nat) :
    encoded k (Walsh.buildCodes k d) = Matrix.stream k (Walsh.table k d).rows.enum := by
  have e : rowsAt k (Walsh.buildCodes k d) (List.range (2^k)) = (Walsh.table k d).rows := by
    unfold rowsAt Character.row
    rw [Walsh.builtSize]
    rfl
  rw [encoded,Character.tail,e]
  rfl
theorem exact (k d : Nat) (r : Bank) (coins : Bits) :
    run (Flow.program writer) (VM.pack (arena (Character.input k (Walsh.buildCodes k d) r))) coins =
      (true,VM.pack (arena (Character.output k (Walsh.buildCodes k d) r))) :=
  Flow.execute (complete k (Walsh.buildCodes k d) r) coins
#print axioms marks
#print axioms complete
#print axioms target
#print axioms exact
end SatReview.Gen.Hist.VM.Character
