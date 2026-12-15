import BodyMachine
namespace SatReview.Gen.Hist.VM
open Names
def declared (n : Nat) (x : Bits) (R : Bits → Prop) := ∃ t, x = unary n t ∧ R t

variable {n : Nat} {x : Bits} {R : Bits → Prop}

theorem noDeclaration : declared n [] R → False := by
  intro h
  cases h with
  | intro t u => cases n <;> cases u.left

theorem shortDeclaration : declared (n+1) (false::x) R → False := by
  intro h
  cases h with
  | intro t u => cases u.left

theorem longDeclaration : declared 0 (true::x) R → False := by
  intro h
  cases h with
  | intro t u => cases u.left

theorem moreDeclared : declared (n+1) (true::x) R ↔ declared n x R := by
  constructor
  · intro h
    cases h with
    | intro t u => exact ⟨t,(List.cons.inj u.left).right,u.right⟩
  · intro h
    cases h with
    | intro t u => exact ⟨t,congrArg (List.cons true) u.left,u.right⟩

theorem endDeclared : declared 0 (false::x) R ↔ R x := by
  constructor
  · intro h
    cases h with
    | intro t u => rw [(List.cons.inj u.left).right]; exact u.right
  · exact fun h => ⟨_,rfl,h⟩

def declareState (p : Nat) (w x y : Bits) : Config := ⟨p,[w,x,y,[],[]]⟩

theorem sendDeclared (a : Bool) (w x y : Bits) :
    Route satCode (declareState 11 (a::w) (true::x) y) 3
      (declareState 11 w x (a::y)) := by
  have m := (take1 pc11 (a::w) (true::x) [y,[],[]]).join (take0 pc13 (a::w) [x,y,[],[]])
  cases a with
  | false => exact m.join (put2 pc14 w x y [[],[]])
  | true => exact m.join (put2 pc15 w x y [[],[]])

theorem backDeclared (a : Bool) (w x y : Bits) :
    Route satCode (declareState 16 w x (a::y)) 2
      (declareState 16 (a::w) x y) := by
  have m := take2 pc16 w x (a::y) [[],[]]
  cases a with
  | false => exact m.join (put0 pc17 w _)
  | true => exact m.join (put0 pc18 w _)
#print axioms noDeclaration
#print axioms shortDeclaration
#print axioms longDeclaration
#print axioms moreDeclared
#print axioms endDeclared
#print axioms sendDeclared
#print axioms backDeclared
end SatReview.Gen.Hist.VM
