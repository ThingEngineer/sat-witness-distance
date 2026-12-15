import ClausesUpdate
namespace SatReview.Gen.Hist.VM.Clauses
open Names Iso SatReview.Gen.Hist.VM.Tableau
def optionsAt (i : Nat) : Rows :=
  [.pick (.cell 0 false i none) (.cell 0 false i (some false)) (.cell 0 false i (some true)),
   .imply (.cell 0 false i none) (.cell 0 false (i+1) none)]

def start (p : Spec) (x : Bits) : Rows :=
  [.pin (.ctrl 0 (pc p.code 0))] ++
  (batch (fun i => [.pin (.cell 0 true i none)]) (cells p x+1) ++
  (batch (fun i => [.pin (.cell 0 false i ((stem x).get? i))]) (stem x).length ++
  (batch (fun i => optionsAt ((stem x).length+i)) (p.limit.bound x.length) ++
  batch (fun i => [.pin (.cell 0 false ((stem x).length+p.limit.bound x.length+i) none)])
    (p.time.bound x.length+1))))

theorem startOk (m : Marks) (p : Spec) (x : Bits) :
    allRows m (start p x) ↔ Initial p x m := by
  unfold start
  apply Iff.trans (cat m _ _)
  constructor
  · intro h
    have a := (cat m _ _).mp h.right
    have b := (cat m _ _).mp a.right
    have c := (cat m _ _).mp b.right
    have e := (every m _ _).mp c.left
    exact ⟨h.left.left,fun i l => ((every m _ _).mp a.left i (Nat.succ_le_succ l)).left,
      fun i l => ((every m _ _).mp b.left i l).left,
      ⟨fun k l => (e k l).left,fun k l => (e k l).right.left⟩,
      fun k l => ((every m _ _).mp c.right k (Nat.succ_le_succ l)).left⟩
  intro h
  refine ⟨⟨h.entry,True.intro⟩,(cat m _ _).mpr ⟨(every m _ _).mpr ?_,
    (cat m _ _).mpr ⟨(every m _ _).mpr ?_,(cat m _ _).mpr
      ⟨(every m _ _).mpr ?_,(every m _ _).mpr ?_⟩⟩⟩⟩
  · exact fun i l => ⟨h.right i (Nat.le_of_succ_le_succ l),True.intro⟩
  · exact fun i l => ⟨h.left i l,True.intro⟩
  · exact fun i l => ⟨h.choice.pick i l,h.choice.stop i l,True.intro⟩
  exact fun i l => ⟨h.rest i (Nat.le_of_succ_le_succ l),True.intro⟩
#print axioms startOk
end SatReview.Gen.Hist.VM.Clauses
