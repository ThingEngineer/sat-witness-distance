import ForgeOpen
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def makeCircle {n : Nat} : Group n → CNF n
  | a::b::xs => circle a b (xs++[a,b])
  | _ => []
def hasTwo (b : Bool) := if b then restCode else wipe 1
def hasOne (b : Bool) := if b then fetch 0 1 ;; fork 0 hasTwo else pass
def groupCode := fork 0 hasOne
def groupBank (s t : Bits) (r : Bank) := window s [] [] [] [] [] t r

theorem circleOk (l : n ≤ d) (g : Group n) (k : g.length ≤ d) (t : Bits) (r : Bank) :
    Good d groupCode (groupBank (points g) t r) (desk [] (back (makeCircle g) t) r) := by
  let y := []::[]::[]::[]::[]::[]::[]::t::r
  cases g with
  | nil => exact chooseBit [] [] ([]::y) false hasOne (idle _ _)
  | cons a g =>
    have p := firstPoint l a (points g) y
    refine chooseBit [] (packetWord (point a) (points g)) ([]::y) true hasOne (p.next ?_)
    cases g with
    | nil =>
      exact chooseBit [] [] (point a::y) false hasTwo (clearAt [[]] (point a) y (pointLen l a))
    | cons b g =>
      have e := Nat.le_trans (Nat.le_add_right g.length 2) k
      exact chooseBit [] (packetWord (point b) (points g)) (point a::y) true hasTwo
        (restOk l a b g e t r)

theorem internalOk (l : n ≤ d) (g : Group n) (k : g.length ≤ d) (t : Bits) (r : Bank) :
    Good d groupCode (groupBank (points g.reverse) t r) (desk [] (back (internal g) t) r) := by
  have h : g.reverse.length = g.length := flippedLength g []
  have u := circleOk l g.reverse (Nat.le_trans (Nat.le_of_eq h) k) t r
  have e : makeCircle g.reverse = internal g := by
    unfold internal
    cases g.reverse with
    | nil => rfl
    | cons a s => cases s <;> rfl
  rw [e] at u
  exact u
#print axioms circleOk
#print axioms internalOk
end SatReview.Gen.Hist.VM.Forge
