import IntakeEnter
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Exit := Flow.join (DetGuest.shift 18 1) (DetGuest.shift 1 0)
theorem ExitOk (z w j a : Bits) (r : Bank) :
    Active.RunsOn Exit ([]::[]::[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::a::r)
      (a::[]::[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::r) := by
  have p0 := DetGuest.shiftOk (i:=18) (j:=1) (F:=fun U V => []::V::[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::U::r)
    ⟨fun V => ⟨[[],V,[],[],[],[],z,[],w,[],[],[],[],[],[],[],j,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[]],[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::U::r,rfl,fun _ => rfl⟩⟩ (a)
  have p1 := DetGuest.shiftOk (i:=1) (j:=0) (F:=fun U V => V::U::[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::r)
    ⟨fun V => ⟨[V],[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[],U::[]::[]::[]::[]::z::[]::w::[]::[]::[]::[]::[]::[]::[]::j::[]::[]::r,rfl,fun _ => rfl⟩⟩ ((rev a []))
  have h := Active.chain (p0) (p1)
  rw [undo] at h
  exact h
#print axioms ExitOk
end SatReview.Gen.Hist.VM.Intake
