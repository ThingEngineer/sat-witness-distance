import DirectLanguage
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem physicalMiss {L : Nat} {y : Bits} (a : Selector.choose L y = false) (z : Bits) :
    run (program L) y z = (true,[false]) ↔ ¬ satLanguage y := by
  apply Iff.trans _ (rejectIff y [])
  rw [runReport,report,if_neg (by rw [a]; decide)]
  cases e : recover y [] with
  | miss b =>
    rw [← untouched y [] b e]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | hit w => exact ⟨(fun t => by cases t),(fun t => by cases t)⟩

theorem physicalHit {L : Nat} {y w : Bits} (z : Bits)
    (h : run (program L) y z = (true,true::w)) :
    Selector.choose L y = false ∧ verifies y w ∧ ∀ v, verifies y v → val v ≤ val w := by
  rw [runReport,report] at h
  cases a : Selector.choose L y with
  | true => rw [if_pos a] at h; cases h
  | false =>
    rw [if_neg (by rw [a]; decide)] at h
    cases e : recover y [] <;> rw [e] at h <;> cases h
    exact ⟨rfl,greatest e⟩

theorem physicalExact (q : Chance) {n : Nat} (g : CNF (n+1)) (h : Width g)
    (l : ¬ fitsAddress q g) (z : Bits) :
    run (program (Walsh.sideLength q)) (putCNF g []) z =
      (true,tag (asReply [] (Walsh.direct g))) := by
  rw [runReport,report,chooseExact,voteNo _ _ _ l,if_neg (by decide),recoverExact g h]

theorem physicalDefer (q : Chance) {n : Nat} (g : CNF n) (l : fitsAddress q g) (z : Bits) :
    run (program (Walsh.sideLength q)) (putCNF g []) z = (true,[]) := by
  rw [runReport,report,chooseExact,voteYes _ _ _ l,if_pos rfl]
#print axioms physicalMiss
#print axioms physicalHit
#print axioms physicalExact
#print axioms physicalDefer
end SatReview.Gen.Hist.VM.Direct
