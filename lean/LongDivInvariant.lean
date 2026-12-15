import LongDivBit
namespace SatReview.Gen.Hist.VM.LongDiv
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def Invariant (B x : Nat) (q : Bits) (i j : Nat) :=
  tidy q ∧ i+j+1 = B ∧ x = i+B*Selector.val q
theorem append (q : Bits) (v : Bool) (h : tidy q) :
    tidy (Revise.prepend v q) ∧ Selector.val (Revise.prepend v q) = bit v+2*Selector.val q := by
  cases q with
  | nil =>
    cases v with
    | false => exact ⟨True.intro,rfl⟩
    | true => exact ⟨⟨True.intro,fun _ => rfl⟩,rfl⟩
  | cons y ys => cases v <;> exact ⟨⟨h,fun e => by cases e⟩,rfl⟩
theorem next {B x i j n s : Nat} {q : Bits} {b v : Bool}
    (h : Invariant B x q i j) (a : n+s = i+j) (e : i+(i+bit b) = n+(i+j+1)*bit v) :
    Invariant B (bit b+2*x) (Revise.prepend v q) n s := by
  have t := LongDiv.append q v h.left
  refine ⟨t.left,by rw [a,h.right.left],?_⟩
  rw [h.right.left] at e
  have w : 2*i = i+i := by rw [Nat.mul_comm,Nat.mul_succ,Nat.mul_one]
  have u : 2*(B*Selector.val q) = B*(2*Selector.val q) := by
    rw [← Rank.reassoc,Nat.mul_comm 2 B,Rank.reassoc]
  rw [h.right.right,Nat.mul_add,w,u,Nat.add_comm (bit b),Nat.add_right_comm _ _ (bit b),
    Nat.add_assoc i i,e,t.right,Nat.mul_add,Nat.add_assoc n]
theorem bitStep {d B x i j : Nat} {q : Bits} (g : Bits) (r : Bank) (b : Bool)
    (h : Invariant B x q i j) (l : B ≤ d) :
    ∃ z n s, Invariant B (bit b+2*x) z n s ∧
      Forge.Walk d 0 step 1 (desk (true::b::g) q i j r) (desk g z n s r) := by
  have u := Nat.le_trans (Nat.le_of_eq h.right.left) l
  have k : i+bit b ≤ i+j+1 := Nat.add_le_add (Nat.le_add_right _ _) (by cases b <;> decide)
  match swingOk g q r u k with
  | ⟨v,n,s,a,e,p⟩ =>
    exact ⟨_,n,s,LongDiv.next h a e,once [] (b::g) _ ((initOk g q r b u).next
      (p.next (finishOk d g q r v n s)))⟩
#print axioms append
#print axioms next
#print axioms bitStep
end SatReview.Gen.Hist.VM.LongDiv
