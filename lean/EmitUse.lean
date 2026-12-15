import EmitMass
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
theorem flipWithin (x y z : Wire) (b : Bool) (ts : Rows) :
    Within ⟨x,y,z,R⟩ (massRows (⟨x,y,flipIf z b⟩::ts)) := by
  cases b
  · exact headSize ⟨x,y,z⟩ ts
  · have h := headSize ⟨x,y,neg z⟩ ts
    exact ⟨h.a,h.b,h.c,h.z⟩

theorem majorWithin (x y z out : Wire) (a : Row) (rs : Rows) :
    Within ⟨x,y,z,out⟩ (massRows (⟨neg x,neg y,out⟩::a::⟨neg x,neg z,out⟩::rs)) := by
  let b : Row := ⟨neg x,neg y,out⟩
  let c : Row := ⟨neg x,neg z,out⟩
  have h := headSize b (a::c::rs)
  have k := (headSize c rs).raise (Nat.le_trans (dropSize a _) (dropSize b _))
  exact ⟨h.a,h.b,k.b,h.c⟩

theorem uses (g : Gate) : Within (args g) (massRows (rows g)) := by
  cases g with
  | alloc x =>
    have h := headSize ⟨x,neg x,R⟩ []
    exact ⟨h.a,h.z,h.z,h.z⟩
  | pin x =>
    have h := headSize ⟨x,x,R⟩ [⟨x,x,neg R⟩]
    exact ⟨h.a,h.z,h.z,h.z⟩
  | raw x y z => exact headSize ⟨liftA x,liftA y,liftA z⟩ []
  | bridge x z => exact headSize ⟨R,x,liftA z⟩ ((rows (.bridge x z)).drop 1)
  | logic f x y i =>
    have h := flipWithin x y (plain i) (!(f false false)) ((rows (.logic f x y i)).drop 2)
    exact h.raise (dropSize ⟨plain i,neg (plain i),R⟩ _)
  | maj x y z i t =>
    let o := liftA (aux i)
    have h := majorWithin (liftA x) (liftA y) (liftA z) o ⟨liftA x,liftA y,neg o⟩
      ((rows (.maj x y z i true)).drop 3)
    cases t
    · exact h.raise (dropSize ⟨o,neg o,R⟩ _)
    · exact h
#print axioms flipWithin
#print axioms majorWithin
#print axioms uses
end SatReview.Gen.Hist.VM.Emit
