import PatchChoose
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bodyP (m p : Program) :=
  Flow.join Save (Flow.join (sampleP m) (Flow.join Swap (Flow.join (defaultP p) selectP)))
theorem bodyOk (m p : Program) (x b : Bits) (h : b.length = fuel m x)
    (y : Bits) (e : (run p x []).snd = y)
    (l : y = [] ∨ y = [false] ∨ ∃ w, y = true::w) :
    Executes (bodyP m p) (Intake.input x b [])
      (pair (Patch.select y (run m x b).snd) (run m x b).snd (VM.zeros 12)) := by
  let z := (run m x b).snd
  have a := SaveOk x b []
  have u := sampleOk m x b (x::[]::VM.zeros 12) h
  have v := SwapOk z x (VM.zeros 12)
  have j := defaultOk p x ([]::z::VM.zeros 12)
  rw [e] at j
  exact Flow.link a (Flow.link u (Flow.link v (Flow.link j (selectOk y z _ l))))

def leave := Flow.join (DetGuest.shift 5 1) (DetGuest.shift 1 0)
theorem leaveOk (a : Bits) (r : Bank) :
    Active.RunsOn leave ([]::[]::[]::[]::[]::a::r) (a::[]::[]::[]::[]::[]::r) := by
  have u := DetGuest.shiftOk (i:=5) (j:=1) (F:=fun x y => []::y::[]::[]::[]::x::r)
    ⟨fun y => ⟨[[],y,[],[],[]],r,rfl,fun _ => rfl⟩,
     fun x => ⟨[[]],[]::[]::[]::x::r,rfl,fun _ => rfl⟩⟩ a
  have v := DetGuest.shiftOk (i:=1) (j:=0) (F:=fun x y => y::x::[]::[]::[]::[]::r)
    ⟨fun y => ⟨[y],[]::[]::[]::[]::r,rfl,fun _ => rfl⟩,
     fun x => ⟨[],x::[]::[]::[]::[]::r,rfl,fun _ => rfl⟩⟩ (rev a [])
  have t := Active.chain u v
  rw [undo] at t
  exact t
#print axioms bodyOk
#print axioms leaveOk
end SatReview.Gen.Hist.VM.Patch
