import ClausesFinite
namespace SatReview.Gen.Hist.VM.Clauses
open Names Iso SatReview.Gen.Hist.VM.Tableau
def copy (c : Code) (N t i : Nat) := both (fun d =>
  batch (fun k => move t i d k (feed d k (c.get? i))) N)
def update (c : Code) (N t : Nat) :=
  batch (fun i => jump c t i ++ copy c N t i) (c.length+1) ++
    both (fun d => [.pin (.cell (t+1) d N none)])

variable (m : Marks)
theorem copyOk (c : Code) (N t i : Nat) :
    allRows m (copy c N t i) ↔ ∀ d k, k < N → ∀ a, m.ctrl t i →
      premise (m.tape t d) a (feed d k (c.get? i)) → m.tape (t+1) d k a := by
  unfold copy
  apply Iff.trans (eachSide _ _)
  exact ⟨fun h d k l => (moveOk _ _ _ _ _ _).mp ((every m _ _).mp (h d) k l),
    fun h d => (every m _ _).mpr (fun k l => (moveOk _ _ _ _ _ _).mpr (h d k l))⟩

theorem updateOk (c : Code) (N t : Nat) :
    allRows m (update c N t) ↔ Rules c N t m := by
  unfold update
  apply Iff.trans (cat m _ _)
  constructor
  · intro h
    have a := (every m _ _).mp h.left
    have b := (eachSide m _).mp h.right
    exact ⟨fun i l => (jumpOk _ _ _ _).mp ((cat m _ _).mp (a i (Nat.succ_le_succ l))).left,
      fun i l => (copyOk _ _ _ _ _).mp ((cat m _ _).mp (a i (Nat.succ_le_succ l))).right,
      fun d => (b d).left⟩
  intro h
  refine ⟨(every m _ _).mpr ?_,(eachSide m _).mpr (fun d => ⟨h.endCell d,True.intro⟩)⟩
  intro i l
  have u := Nat.le_of_succ_le_succ l
  exact (cat m _ _).mpr ⟨(jumpOk _ _ _ _).mpr (h.jump i u),
    (copyOk _ _ _ _ _).mpr (h.copy i u)⟩
#print axioms copyOk
#print axioms updateOk
end SatReview.Gen.Hist.VM.Clauses
