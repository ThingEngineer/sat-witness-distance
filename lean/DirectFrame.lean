import DirectListing
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def framed (r : Bank) (s : Config) : Config := ⟨70+s.pc,s.data++r⟩

theorem framedStep (r : Bank) {s u : Config} (h : Step satCode s u) :
    Step code (framed r s) (framed r u) := by
  cases h with
  | put xs x ys e =>
    unfold framed
    dsimp only
    rw [catLaw,catLaw]
    exact Step.put xs x (ys++r) (checkerAt e)
  | take xs x ys e =>
    unfold framed
    dsimp only
    rw [catLaw,catLaw]
    cases x with
    | nil => exact Step.take xs [] (ys++r) (checkerAt e)
    | cons v x => cases v <;> exact Step.take xs (_::x) (ys++r) (checkerAt e)

theorem framedRoute (r : Bank) {s u : Config} {n : Nat} (h : Route satCode s n u) :
    Route code (framed r s) n (framed r u) := by
  induction h with
  | stay => exact Route.stay _
  | one a => exact Route.one (framedStep r a)
  | join _ _ l k => exact l.join k
  | weaken _ l i => exact i.weaken l

def saved (x y b j w : Bits) (r : Bank) := x::y::b::j::w::[]::r

def back : Bool → Nat
  | false => 32
  | true => 37

theorem returnJump {p : Nat} {v : Bool} (h : At satCode p (.halt v))
    (a b c d e x y z j w : Bits) (r : Bank) :
    let t := [a,b,c,d,e] ++ saved x y z j w r
    Route code ⟨70+p,t⟩ 1 ⟨back v,t⟩ := by
  cases v <;> exact Route.one (Step.take [a,b,c,d,e,x,y,z,j,w] [] r (checkerAt h))
#print axioms framedStep
#print axioms framedRoute
#print axioms returnJump
end SatReview.Gen.Hist.VM.Direct
