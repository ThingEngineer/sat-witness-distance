import LongDivDivision
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def openCode := put 2 false ;; put 4 false ;; eat 5
def closeCode := eat 2 ;; wipe 5
def block := openCode ;; runCode ;; closeCode
def input (x z : Bits) (b : Nat) (r : Bank) :=
  packetWord x z::[]::[]::[]::[]::Roster.ticks b::[]::r
def result (q z : Bits) (i : Nat) (r : Bank) :=
  z::q::[]::[]::Roster.ticks i::[]::[]::r
theorem deviceOk {d k : Nat} (l : k+1 ≤ d) (x z : Bits) (r : Bank) (m : x.length ≤ d) :
    Good d block (LongDiv.input x z (k+1) r)
      (result (Forge.binary (Selector.val x/(k+1))) z (Selector.val x%(k+1)) r) := by
  let t := packetWord x z
  let v := Roster.ticks (k+1)
  have a := Forge.write d [t,[]] [] ([]::[]::v::[]::r) false
  have b := Forge.write d [t,[],[false],[]] [] (v::[]::r) false
  have c := dropBit d [t,[],[false],[],[false]] (Roster.ticks k) ([]::r) true
  match divMod l x z r m with
  | ⟨j,e,h⟩ =>
    let q := Forge.binary (Selector.val x/(k+1))
    let i := Roster.ticks (Selector.val x%(k+1))
    have p : (Roster.ticks j).length ≤ d := by
      rw [Roster.ticks,markersLen]
      exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e))) l
    have u := dropBit d [z,q] [] ([]::i::Roster.ticks j::[]::r) (Revise.live q)
    have g := clearAt [z,q,[],[],i] (Roster.ticks j) ([]::r) p
    exact (a.next (b.next c)).next (h.next (u.next g))
def machine : Piece := ⟨LongDiv.block.code,Forge.price LongDiv.block⟩
theorem division {b : Nat} (p : 0 < b) (x z : Bits) (r : Bank) :
    Executes machine (LongDiv.input x z b r)
      (result (Forge.binary (Selector.val x/b)) z (Selector.val x%b) r) := by
  cases b with
  | zero => cases p
  | succ k =>
    let a := LongDiv.input x z (k+1) r
    exact Flow.charge (deviceOk (Character.marks (k:=k+1)
      (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) x z r
      (Matrix.divide x z (Flow.field (x:=a) (.head _))).left)
#print axioms deviceOk
#print axioms division
end SatReview.Gen.Hist.VM.LongDiv
