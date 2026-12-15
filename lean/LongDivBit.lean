import LongDivSwing
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def desk (g q : Bits) (i j : Nat) (r : Bank) :=
  g::q::[Revise.live q]::[]::LongDiv.pair i j ([]::r)
def push (b : Bool) := if b then put 6 true else pass
def init := Start.twin 4 6 ;; put 3 false ;; Forge.fork 0 LongDiv.push
def finish := Forge.fork 3 (fun b => Forge.fork 2 (Revise.insert b))
def step := LongDiv.init ;; swing ;; LongDiv.finish
theorem initOk {d i j : Nat} (g q : Bits) (r : Bank) (b : Bool) (l : i+j+1 ≤ d) :
    Good d LongDiv.init (desk (b::g) q i j r)
      (state g q false i j (i+bit b) r) := by
  let z := Roster.ticks j
  let w := Roster.ticks i
  let a := [Revise.live q]
  have m : (Roster.ticks i).length ≤ d := by
    rw [Roster.ticks,markersLen]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) l
  have h := twinOk (i:=3) (j:=5) (F:=fun U V => q::a::[]::U::z::V::r)
    ⟨fun V => ⟨[q,a,[]],z::V::r,rfl,fun _ => rfl⟩,
      fun U => ⟨[q,a,[],U,z],r,rfl,fun _ => rfl⟩⟩ w (b::g) m
  have y := Forge.write d [b::g,q,a] [] (w::z::w::r) false
  apply h.next
  apply y.next
  apply chooseBit [] g (q::a::[false]::w::z::w::r) b LongDiv.push
  cases b with
  | false => exact idle _ _
  | true => exact Forge.write d [g,q,a,[false],w,z] w r true
theorem finishOk (d : Nat) (g q : Bits) (r : Bank) (v : Bool) (i j : Nat) :
    Good d LongDiv.finish (cell g q v i j ([]::r)) (desk g (Revise.prepend v q) i j r) := by
  let t := LongDiv.pair i j ([]::r)
  have u := chooseBit [g,q] [] ([]::t) (Revise.live q) (Revise.insert v)
    (Revise.insertOk d g q (Roster.ticks i) (Roster.ticks j::[]::r) v)
  exact chooseBit [g,q,[Revise.live q]] [] t v (fun b => Forge.fork 2 (Revise.insert b)) u
#print axioms initOk
#print axioms finishOk
end SatReview.Gen.Hist.VM.LongDiv
