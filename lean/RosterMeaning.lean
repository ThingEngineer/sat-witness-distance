import RosterDevice
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def produced (j i : Nat) (ys : List Nat) :=
  Emit.expand (selectionLog j ys i).gates

theorem decoded {i : Nat} (pos : 0 < i) (j : Nat) (ys : List Nat) (a : Env)
    (ok : valid a (produced j i ys)) :
    let z := selection j ys i
    ∃ k, k < 2^j ∧ rootsRead a z.value.fst = wordOf j k ∧
      rootsRead a z.value.snd = wordOf j (ys.getD k 0) := by
  have h := selectionLaw j i ys pos
  rw [produced,(selectionLog j ys i).agrees] at ok
  cases h.index a ok with
  | intro k hk =>
    have l := hk.left
    rw [(leafNames j i).len] at l
    exact ⟨k,l,h.output a k ok hk⟩

theorem completeRows {i : Nat} (pos : 0 < i) (j : Nat) (ys : List Nat) (a : Env)
    (k : Nat) (l : k < 2^j) :
    let z := selection j ys i
    ∃ b, preserve a b i ∧ valid b (produced j i ys) ∧
      rootsRead b z.value.fst = wordOf j k ∧
      rootsRead b z.value.snd = wordOf j (ys.getD k 0) := by
  have h := selectionLaw j i ys pos
  rw [produced,(selectionLog j ys i).agrees]
  cases h.existsAt a k l with
  | intro b hb => exact ⟨b,hb.left,hb.right.left,h.output b k hb.right.left hb.right.right⟩
#print axioms decoded
#print axioms completeRows
end SatReview.Gen.Hist.VM.Roster
