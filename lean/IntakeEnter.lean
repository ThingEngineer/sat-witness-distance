import IntakeDecode
namespace SatReview.Gen.Hist.VM.Intake
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Enter := Flow.join (DetGuest.shift 2 1) (Flow.join (DetGuest.shift 1 21) (Flow.join (DetGuest.shift 0 1) (DetGuest.shift 1 4)))
theorem EnterOk (x b : Bits) (r : Bank) :
    Active.RunsOn Enter (x::[]::b::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
      ([]::[]::[]::[]::x::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::b::r) := by
  have p0 := DetGuest.shiftOk (i:=2) (j:=1) (F:=fun U V => x::V::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r)
    ⟨fun V => ⟨[x,V],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x],U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (b)
  have p1 := DetGuest.shiftOk (i:=1) (j:=21) (F:=fun U V => x::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r)
    ⟨fun V => ⟨[x],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[x,U,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],r,rfl,fun _ => rfl⟩⟩ ((rev b []))
  have p2 := DetGuest.shiftOk (i:=0) (j:=1) (F:=fun U V => U::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r)
    ⟨fun V => ⟨[],V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[U],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r,rfl,fun _ => rfl⟩⟩ (x)
  have p3 := DetGuest.shiftOk (i:=1) (j:=4) (F:=fun U V => []::U::[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r)
    ⟨fun V => ⟨[[]],[]::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],U,[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(rev (rev b []) [])::r,rfl,fun _ => rfl⟩⟩ ((rev x []))
  have h := Active.chain (p0) (Active.chain (p1) (Active.chain (p2) (p3)))
  rw [undo,undo] at h
  exact h
#print axioms EnterOk
end SatReview.Gen.Hist.VM.Intake
