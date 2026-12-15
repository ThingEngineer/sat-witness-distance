import EmitTemplate
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def truthCode (x y : Bool) := Forge.fork 0 (fun b => lineCode (truth x y b))
def logicCode := truthCode true true ;; truthCode true false ;;
  truthCode false true ;; truthCode false false ;; lineCode (declareLine .c)
def truthBits (f : Op2) (g : Bits) := f true true::f true false::f false true::f false false::g

theorem oneTruth {d : Nat} (v : Args) (h : Fits v d) (a b z : Bool) :
    Issues d (truthCode a b) v (fun g => z::g) [rowAt v (truth a b z)] :=
  Issues.tag (P:=fun u => lineCode (truth a b u)) z (lineOk v h _)

theorem truthRow (v : Args) (f : Op2) (x y : Bool) :
    rowAt v (truth x y (f x y)) = forbidden f v.a v.b v.c x y := rfl

theorem logicOk {d : Nat} (f : Op2) (x y : Wire) (i : Nat)
    (h : Fits (args (.logic f x y i)) d) :
    Issues d logicCode (args (.logic f x y i)) (truthBits f) (rows (.logic f x y i)) := by
  let v := args (.logic f x y i)
  have a := oneTruth v h true true (f true true)
  have b := oneTruth v h true false (f true false)
  have c := oneTruth v h false true (f false true)
  have e := oneTruth v h false false (f false false)
  exact a.thenDo (b.thenDo (c.thenDo (e.thenDo (lineOk v h (declareLine .c)))))
#print axioms oneTruth
#print axioms truthRow
#print axioms logicOk
end SatReview.Gen.Hist.VM.Emit
