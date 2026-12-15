import StartCore
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem ceilingSize (e : Nat) : ceiling e = 12*(e+3)+1 := by
  have t : e+3 + 5*(e+3) = 6*(e+3) := by
    rw [show 6=1+5 from rfl,Rank.addProduct,Nat.one_mul]
  unfold ceiling K lengthID freshAt widthOf
  rw [t,← Rank.reassoc]

theorem sourceRoom {e : Nat} (g : CNF (e+1)) (r : Bank) :
    e+3 ≤ (pack (putCNF g []::r)).length := by
  have h : e+2 ≤ (putCNF g []).length := by
    rw [putCNF,unarySize]
    exact Nat.le_add_right _ _
  rw [frameCost,cellCost]
  have t := Nat.mul_le_mul_right (putCNF g []).length (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at t
  exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans h t)) (Nat.le_add_right _ _)

def inlet {e : Nat} (g : CNF (e+1)) (v : Nat) (u t : Bits) (r : Bank) :=
  arena (beginAt t (putCNF g []) (putNumber v u) r)

theorem encodedRoom (v : Nat) (u : Bits) :
    (Forge.binary v).length ≤ (putNumber v u).length := by
  rw [numberLen]
  have t := Nat.mul_le_mul_right (Forge.binary v).length (by decide : 1 ≤ 2)
  rw [Nat.one_mul] at t
  exact Nat.le_trans t (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))

theorem paidSize {e : Nat} (g : CNF (e+1)) (v : Nat) (u : Bits) (t : Bits) (r : Bank) :
    let s := (pack (inlet g v u t r)).length
    ceiling e ≤ 13*s ∧ (Forge.binary v).length ≤ 13*s := by
  let s := (pack (inlet g v u t r)).length
  let w := arena [t,[],[],[],[],[],[],[],[],[],[]]
  let a := putNumber v u::[]::[]::r
  have l := packedTail w (putCNF g []::a)
  have b : e+3 ≤ s := Nat.le_trans (sourceRoom g a) l
  have k : 1 ≤ s := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) b
  have p : s ≤ 13*s := by
    have y := Nat.mul_le_mul_right s (by decide : 1 ≤ 13)
    rw [Nat.one_mul] at y
    exact y
  have t1 : ceiling e ≤ 13*s := by
    rw [ceilingSize,show 13=12+1 from rfl,Rank.addProduct,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 12 b) k
  exact ⟨t1,Nat.le_trans (encodedRoom v u) (Nat.le_trans (frameFits (putNumber v u) ([]::[]::r)).left
    (Nat.le_trans (frameFits (putCNF g []) a).right (Nat.le_trans l p)))⟩
#print axioms ceilingSize
#print axioms sourceRoom
#print axioms encodedRoom
#print axioms paidSize
end SatReview.Gen.Hist.VM.Start
