import EmitExpand
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def render : List Line → Forge.Block
  | [] => pass
  | w::ws => render ws ;; lineCode w

theorem renderOk {d : Nat} (v : Args) (h : Fits v d) (ws : List Line) :
    Issues d (render ws) v id (ws.map (rowAt v)) := by
  induction ws with
  | nil => exact fun _ _ _ _ => idle _ _
  | cons w _ ih => exact ih.thenDo (lineOk v h w)

def yes (p : Pin) : Ref := ⟨p,false⟩
def no (p : Pin) : Ref := ⟨p,true⟩
def declareLine (p : Pin) : Line := ⟨yes p,no p,yes .base⟩
def pins : List Line := [⟨yes .a,yes .a,yes .base⟩,⟨yes .a,yes .a,no .base⟩]
def literalRow : Line := ⟨yes .a,yes .b,yes .c⟩
def truth (a b val : Bool) : Line := ⟨⟨.a,a⟩,⟨.b,b⟩,⟨.c,!val⟩⟩
def bridgeLines : List Line :=
  [truth false false true,truth false true false,truth true false false,truth true true true]
def duo (p q : Pin) : List Line :=
  [⟨no p,no q,yes .z⟩,⟨yes p,yes q,no .z⟩]
def majorityLines (terminal : Bool) : List Line :=
  let ps := duo .a .b ++ duo .a .c ++ duo .b .c
  if terminal then ps else declareLine .z::ps

theorem bridgeTable (x : Wire) (a : Aux) :
    bridgeLines.map (rowAt (args (.bridge x a))) = rows (.bridge x a) := rfl
theorem majTable (x y z : Aux) (i : Nat) (t : Bool) :
    (majorityLines t).map (rowAt (args (.maj x y z i t))) = rows (.maj x y z i t) := by
  cases t <;> rfl
#print axioms renderOk
#print axioms bridgeTable
#print axioms majTable
end SatReview.Gen.Hist.VM.Emit
