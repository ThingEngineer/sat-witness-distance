import ForgeFetch
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def twin : Bits → Bits → Bool
  | [],[] => true
  | false::a,false::b => twin a b
  | true::a,true::b => twin a b
  | _,_ => false

theorem twinLaw (a b : Bits) : twin a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> constructor <;> intro h <;> first | rfl | cases h
  | cons v a ih =>
    cases b with
    | nil => cases v <;> constructor <;> intro h <;> cases h
    | cons w b =>
      cases v <;> cases w
      all_goals constructor
      all_goals intro e
      all_goals first | exact congrArg _ ((ih b).mp e) | cases e
      all_goals exact (ih a).mpr rfl

def compareCode : Listing :=
  [.take 2 1 2 3, .take 3 7 4 4, .take 3 4 0 4, .take 3 4 4 0,
   .take 2 5 4 4, .take 3 6 5 5, .put 4 false 8, .put 4 true 8]
def pairBank (x y a : Bits) (r : Bank) : Bank := []::[]::x::y::a::r

theorem clash (x y a : Bits) (r : Bank) :
    Route compareCode ⟨4,pairBank x y a r⟩ (x.length+y.length+3)
      ⟨8,arena ((false::a)::r)⟩ := by
  have p := drainAt [[],[]] (show At compareCode 4 (.take 2 5 4 4) from rfl) x (y::a::r)
  have q := drainAt [[],[],[]] (show At compareCode 5 (.take 3 6 5 5) from rfl) y (a::r)
  have u := Route.one (Step.put [[],[],[],[]] a r (show At compareCode 6 (.put 4 false 8) from rfl))
  have e := (p.join q).join u
  rw [Nat.add_right_comm x.length 1,← Nat.add_assoc x.length] at e
  exact e
#print axioms twinLaw
#print axioms clash
end SatReview.Gen.Hist.VM.Forge
