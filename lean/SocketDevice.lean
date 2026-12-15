import SocketFields
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
theorem coversSize (s p : Nat) : s ≤ allowance s p := by
  have h1 : s ≤ s + K (s+p+p+p*p+p*p) := Nat.le_add_right _ _
  have h2 := Nat.le_trans h1 (Nat.le_add_left _ ((2*p+2)*p+1))
  have h3 := Nat.le_trans h2 (Nat.le_add_left _ (p+1))
  exact Nat.le_trans (Nat.le_trans h3 (Nat.le_add_left _ (Canopy.envelope s p)))
    (Nat.le_add_right _ (2*p))

theorem lookupExact {n i : Nat} (f : CNF n) (L : Nat) (p : Constants) (g : Bits)
    (pos : 0 < i) (hi : i ≤ g.length) (ys : List Nat) (len : ys.length ≤ 2^height f L)
    (addr : Bus) (h : ∀ x, x ∈ addr → x.pos = true) (width : height f L ≤ addr.length)
    (r : Bank) (coins : Bits) :
    run (lookupMachine L) (VM.pack (packet f L g i ys addr r)) coins =
      (true,VM.pack (arena (afterLookup p g i (height f L) ys addr (putCNF f []::r)))) := by
  let s := bytes f L g i ys addr r
  let P := Canopy.period L s
  let d := allowance s P
  have a := given f L g i ys addr r
  have b := heightCap f L a.right.right.right
  have z := Nat.le_trans hi a.left
  have u := Roster.room b z a.right.left len (Nat.le_refl _)
  have k := enough u b
  have t := Roster.room b z a.right.left len (Nat.le_add_right _ (2*P))
  have hr : Trial.Ready d addr := by
    intro x hx
    exact ⟨h x hx,Nat.le_trans (Divider.keyFits addr x hx)
      (Nat.le_trans a.right.right.left (coversSize s P))⟩
  have w := selectionReady p addr pos hr width k (Nat.le_of_succ_le t.start.height)
  have program := lookupOk p addr t w g (putCNF f []::r)
  exact timedDeviceRun program.sound (lookupFee L).clock
    (Nat.le_trans (lookupCode.paid.covers d) ((lookupFee L).covers s)) coins
#print axioms coversSize
#print axioms lookupExact
end SatReview.Gen.Hist.VM.Socket
