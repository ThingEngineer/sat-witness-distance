import EmulateTable
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def stacks (s : Snapshot) (r : Bank) :=
  bits s.a.here::bits s.a.past::bits s.b.here::bits s.b.past::r
def saved (a : Nat → Nat) (s : Snapshot) (b : Bits) (r : Bank) : Config :=
  ⟨a s.pc,b::stacks s r⟩

theorem tapeStep {P : Listing} {a : Nat → Nat} {p : Nat} {out : Ports} {c : Cmd}
    (l : At P p (Emulate.dispatch p a out c)) (u : Placed P (p+1) (payload (p+1) a c))
    (s : Snapshot) (v : Bool) (b : Bits) (r : Bank) (e : ∀ w, c ≠ .halt w) :
    Route P ⟨p,(v::b)::stacks s r⟩ 9 (saved a (TapeTM.step s v c) b r) := by
  cases c with
  | halt w => exact False.elim (e w rfl)
  | toss z o =>
    cases v <;> exact (take0 l _ _).weaken (by decide : 1 ≤ 9)
  | inspect d x y z =>
    have w : Route P ⟨p,(v::b)::stacks s r⟩ 1 ⟨p+1,b::stacks s r⟩ := by
      cases v <;> exact take0 l _ _
    cases d with
    | false =>
      let t := bits s.b.here::bits s.b.past::r
      have h : PairAt 1 2 (fun m n => b::m::n::t) :=
        ⟨fun n => ⟨[b],n::t,rfl,fun _ => rfl⟩,
         fun m => ⟨[b,m],t,rfl,fun _ => rfl⟩⟩
      exact w.join (inspectOk h s.a a x y z u)
    | true =>
      let f := bits s.a.here
      let g := bits s.a.past
      have h : PairAt 3 4 (fun m n => b::f::g::m::n::r) :=
        ⟨fun n => ⟨[b,f,g],n::r,rfl,fun _ => rfl⟩,
         fun m => ⟨[b,f,g,m],r,rfl,fun _ => rfl⟩⟩
      exact w.join (inspectOk h s.b a x y z u)
#print axioms tapeStep
end SatReview.Gen.Hist.VM.Emulate
