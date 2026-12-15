import GrovePrice
namespace SatReview.Gen.Hist.VM.Grove
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
theorem signalRoom {d : Nat} (xs : Signals) (h : (stream xs []).length ≤ d) :
    small d xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [stream,signal,List.length_cons,packetLen] at h
    have b := Nat.le_of_succ_le h
    have p := Nat.mul_le_mul_right (keyA x).length (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at p
    exact ⟨Nat.le_trans p (Nat.le_trans (Nat.le_succ _)
      (Nat.le_trans (Nat.le_add_right _ _) b)),ih (Nat.le_trans (Nat.le_add_left _ _) b)⟩

def startG (g : Bits) (i : Nat) (xs : Signals) (r : Nat) (tail : Bank) :=
  arena (stage g i xs ++ (markers r [false]::tail))
def bytesG (g : Bits) (i : Nat) (xs : Signals) (r : Nat) (tail : Bank) :=
  (VM.pack (startG g i xs r tail)).length

theorem treeFields (g : Bits) (i : Nat) (xs : Signals) (r : Nat) (tail : Bank) :
    let b := bytesG g i xs r tail
    g.length ≤ b ∧ (stream xs []).length ≤ b ∧ xs.length+1 ≤ b ∧ r+1 ≤ b := by
  let u := markers xs.length [false]
  let m := markers r [false]
  let a := []::u::[]::m::tail
  let v := stream xs []
  let p := evenKey i::[]::[]::[]::v::a
  have t : (VM.pack (v::a)).length ≤ bytesG g i xs r tail :=
    packedTail (arena [g,evenKey i,[],[],[]]) _
  have b := Nat.le_trans (frameFits v a).right t
  have k := Nat.le_trans (frameFits [] (u::[]::m::tail)).right b
  have f := Nat.le_trans (frameFits u ([]::m::tail)).right k
  have y := Nat.le_trans (frameFits [] (m::tail)).right f
  exact ⟨Nat.le_trans (frameFits g p).left (packedTail [[],[],[],[]] _),
    Nat.le_trans (frameFits v a).left t,
    Nat.le_trans (Nat.le_of_eq (markersLen xs.length [false]).symm)
      (Nat.le_trans (frameFits u _).left k),
    Nat.le_trans (Nat.le_of_eq (markersLen r [false]).symm)
      (Nat.le_trans (frameFits m _).left y)⟩
#print axioms signalRoom
#print axioms treeFields
end SatReview.Gen.Hist.VM.Grove
