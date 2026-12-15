import UnaryCalcFields
namespace SatReview.Gen.Hist.VM.UnaryCalc
open Names Iso Aff Selector Schedule
abbrev Text := Args → Bits → Bits
structure Writer (f : Text) where
  code : Listing
  time : Args → Nat
  fee : Fee time
  run : ∀ a z s r, Runs code (bank a z 0 s r) (time a) (bank a (f a z) 0 s r)

variable {f g : Text}
def Writer.cat (u : Writer f) (v : Writer g) : Writer (fun a z => f a (g a z)) :=
  ⟨connect v.code u.code,_,v.fee.add u.fee,fun a z s r =>
    (v.run a z s r).thenRun (u.run a _ s r)⟩
def Writer.cast (u : Writer f) (e : ∀ a z, f a z = g a z) : Writer g :=
  ⟨u.code,u.time,u.fee,fun a z s r => by rw [← e]; exact u.run a z s r⟩
def blank : Writer (fun _ z => z) := ⟨[],_,Fee.fixed 0,fun _ _ _ _ => Route.stay _⟩
def bitOut (v : Bool) : Writer (fun _ z => v::z) :=
  ⟨Aff.push 0 v,_,Fee.fixed 1,fun a z s r =>
    pushRun [] z (Tableau.stem a.x::[]::[]::[]::[]::[]::s::fields a r) v⟩

theorem marksRun (a : Args) (z s : Bits) (r : Bank) (k : Nat) :
    Runs (Schedule.cycle (Aff.push 0 true)) (bank a z 0 (Schedule.counter k s) r)
      (loopCost 1 k) (bank a (Forge.markers k z) 0 s r) := by
  induction k generalizing z with
  | zero => exact cycleEnd _ (UnaryCalc.head a z) [] [] s (fields a r)
  | succ k ih =>
    rw [loopTick,← Forge.markersSucc]
    exact Schedule.cycleStep (h:=UnaryCalc.head a z) (h':=UnaryCalc.head a (true::z))
      (a:=[]) (b:=[]) (c:=[]) (d:=[]) (s:=Schedule.counter k s) (r:=fields a r)
      (u:=fields a r) ((bitOut true).run a z _ r) (ih (true::z))

def marksOut {n : Args → Nat} (e : Expr n) : Writer (fun a z => Forge.markers (n a) z) :=
  ⟨connect (connect e.listing saveCount) (Schedule.cycle (Aff.push 0 true)),_,
    (e.cost.add e.size.stashFee).add ((Fee.fixed 1).loop e.size),
    fun a z s r => ((e.run a z s r).thenRun
      (saveCountRun (UnaryCalc.head a z) _ s (fields a r))).thenRun (marksRun a z s r _)⟩
#print axioms marksRun
end SatReview.Gen.Hist.VM.UnaryCalc
