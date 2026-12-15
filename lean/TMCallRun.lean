import TMCallPrefix
namespace SatReview.Gen.Hist.VM.TMCall
open Names Iso Aff Selector Schedule Query Forge TapeTM
theorem lift {P Q : Listing} {s u : Config} {n : Nat}
    (l : Placed P 0 Q) (h : Route Q s n u) : Route P s n u := by
  have f {i : Nat} {op : Ins} (e : At Q i op) : At P i op := by
    have v := l i op e
    rw [Nat.zero_add] at v
    exact v
  induction h with
  | stay => exact Route.stay _
  | one a =>
    cases a with
    | put x y z e => exact Route.one (Step.put x y z (f e))
    | take x y z e => exact Route.one (Step.take x y z (f e))
  | join _ _ a b => exact a.join b
  | weaken _ e a => exact a.weaken e

def enterTime (x t : Nat) := movingTime x t + ((2*x+1)+(3*x+1))
theorem enter (j : Nat) (x b : Bits) (r : Bank) :
    Route (setup j) ⟨0,x::[]::b::[]::r⟩ (enterTime x.length b.length)
      ⟨j,b::cells x::[]::[]::r⟩ := by
  have a := TMCall.lift (placedParts (placed (setup j))).left (reorder x b r)
  have v := build j (rev x []) b [] ([]::r)
  rw [revLen,List.length_nil,Nat.add_zero,undo] at v
  exact a.join ((TMCall.reverse j x b [] ([]::r)).join v)

def entry (c : TapeTM.Table) (post : Listing) (out : Ports) :=
  Emulate.address c (19+post.length) out.fault 0
def code (c : TapeTM.Table) (post : Listing) (out : Ports) :=
  setup (entry c post out) ++ (post ++ Emulate.program c (19+post.length) out)
def fee (x t : Nat) := enterTime x t + (9*t+1)

theorem execute (c : TapeTM.Table) (post : Listing) (out : Ports) (x b : Bits) :
    ∃ s, Route (TMCall.code c post out) ⟨0,x::[]::b::[]::[]::[]::[]⟩ (TMCall.fee x.length b.length) s ∧
      Emulate.Ended out [[]] (TapeTM.compute c b.length (TapeTM.start x) b) s := by
  have a := placedParts (placed (TMCall.code c post out))
  have w := placedParts a.right
  have z := Emulate.interpreter (p:=19+post.length) (c:=c) (out:=out) w.right
    (TapeTM.start x) b [[]]
  cases z with
  | intro s u =>
    refine ⟨s,?_,u.right⟩
    exact (TMCall.lift a.left (enter _ x b [[],[]])).join u.left
#print axioms lift
#print axioms enter
#print axioms execute
end SatReview.Gen.Hist.VM.TMCall
