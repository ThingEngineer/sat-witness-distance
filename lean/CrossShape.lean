import CrossFit
namespace SatReview.Gen.Hist.VM.Cross
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem portKeys (a : Socket.Pins) (j : Nat) :
    (Socket.planP a j).value.length = j ∧ ∀ x, x ∈ (Socket.planP a j).value → x.pos = true := by
  induction j with
  | zero =>
    refine ⟨rfl,?_⟩
    intro x hx
    cases hx
  | succ j ih =>
    rw [Socket.newWire]
    refine ⟨congrArg Nat.succ ih.left,?_⟩
    intro x hx
    cases hx with
    | head => rfl
    | tail _ t => exact ih.right _ t

theorem outputKeys (a : Flow.Data) : (found a).value.length = a.j ∧
    ∀ x, x ∈ (found a).value → x.pos = true := by
  let p := Socket.pins (consts a.e) (divided a).value.snd a.j (divided a).next a.m.kept
  have e : (found a).value.reverse = (Socket.planP p a.j).value :=
    (Socket.lookupShape _ _ _ _ _).right
  have t := portKeys p a.j
  rw [← e] at t
  exact ⟨(revLength (found a).value []).symm.trans t.left,
    fun x hx => t.right x ((reverseLists _ _).mpr hx)⟩
#print axioms portKeys
#print axioms outputKeys
end SatReview.Gen.Hist.VM.Cross
