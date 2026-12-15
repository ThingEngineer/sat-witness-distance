import ForgeCompare
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem twinRun (x y a : Bits) (r : Bank) :
    Runs compareCode (pairBank x y a r) (x.length+y.length+5)
      (arena ((twin x y::a)::r)) := by
  have p : At compareCode 0 (.take 2 1 2 3) := rfl
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact (((Route.one (Step.take [[],[]] [] ([]::a::r) p)).join (Route.one (Step.take [[],[],[]] [] (a::r)
        (show At compareCode 1 (.take 3 7 4 4) from rfl)))).join (Route.one (Step.put [[],[],[],[]] a r (show At compareCode 7 (.put 4 true 8) from rfl)))).weaken (by decide : 3 ≤ 5)
    | cons v y =>
      rw [List.length_nil,Nat.zero_add,List.length_cons]
      have e : 2+(0+y.length+3) ≤ y.length+1+5 := by
        rw [Nat.zero_add,Nat.add_comm 2]
        exact Nat.le_succ _
      cases v
      · exact (((Route.one (Step.take [[],[]] [] ((false::y)::a::r) p)).join (Route.one (Step.take [[],[],[]] (false::y) (a::r)
        (show At compareCode 1 (.take 3 7 4 4) from rfl)))).join (clash [] y a r)).weaken e
      · exact (((Route.one (Step.take [[],[]] [] ((true::y)::a::r) p)).join (Route.one (Step.take [[],[],[]] (true::y) (a::r)
        (show At compareCode 1 (.take 3 7 4 4) from rfl)))).join (clash [] y a r)).weaken e
  | cons u x ih =>
    cases y with
    | nil =>
      rw [List.length_cons,List.length_nil,Nat.add_zero]
      have e : 2+(x.length+0+3) ≤ x.length+1+5 := by
        rw [Nat.add_comm 2]
        exact Nat.le_succ _
      cases u
      · exact (((Route.one (Step.take [[],[]] (false::x) ([]::a::r) p)).join (Route.one (Step.take [[],[],x] [] (a::r)
        (show At compareCode 2 (.take 3 4 0 4) from rfl)))).join (clash x [] a r)).weaken e
      · exact (((Route.one (Step.take [[],[]] (true::x) ([]::a::r) p)).join (Route.one (Step.take [[],[],x] [] (a::r)
        (show At compareCode 3 (.take 3 4 4 0) from rfl)))).join (clash x [] a r)).weaken e
    | cons v y =>
      rw [List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ x.length y.length]
      have g : Nat.succ (Nat.succ (x.length+y.length))+5 = 2+(x.length+y.length+5) := by
        rw [← Nat.add_assoc 2,Nat.add_comm 2 (x.length+y.length)]
      rw [g]
      have e : 2+(x.length+y.length+3) ≤ 2+(x.length+y.length+5) :=
        Nat.add_le_add_left (Nat.add_le_add_left (by decide : 3 ≤ 5) _) _
      cases u <;> cases v
      · exact ((Route.one (Step.take [[],[]] (false::x) ((false::y)::a::r) p)).join (Route.one (Step.take [[],[],x] (false::y) (a::r)
        (show At compareCode 2 (.take 3 4 0 4) from rfl)))).join (ih y)
      · exact (((Route.one (Step.take [[],[]] (false::x) ((true::y)::a::r) p)).join (Route.one (Step.take [[],[],x] (true::y) (a::r)
        (show At compareCode 2 (.take 3 4 0 4) from rfl)))).join (clash x y a r)).weaken e
      · exact (((Route.one (Step.take [[],[]] (true::x) ((false::y)::a::r) p)).join (Route.one (Step.take [[],[],x] (false::y) (a::r)
        (show At compareCode 3 (.take 3 4 4 0) from rfl)))).join (clash x y a r)).weaken e
      · exact ((Route.one (Step.take [[],[]] (true::x) ((true::y)::a::r) p)).join (Route.one (Step.take [[],[],x] (true::y) (a::r)
        (show At compareCode 3 (.take 3 4 4 0) from rfl)))).join (ih y)
#print axioms twinRun
end SatReview.Gen.Hist.VM.Forge
