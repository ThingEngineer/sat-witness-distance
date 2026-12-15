import AffineTransducer
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
theorem requestSize {n : Nat} (g : CNF n) (j : Nat) (a : Bits) (l : j ≤ n) :
    (request g j a).length = (putCNF g []).length + (2*a.length+2) := by
  have e (u v t : Nat) : j+1+(u+1+(v+1+t)) = j+v+1+t+(u+2) := by
    rw [Nat.add_comm (u+1),← Nat.add_assoc,← Nat.add_assoc,
        Nat.add_right_comm j 1, ← Nat.add_assoc j (v+1) t,
        Nat.add_assoc _ 1 u,Nat.add_comm 1 u]
    rfl
  rw [request,unarySize,frameLength,unarySize,putCNF,unarySize,e,reconstructCount l]
  rfl

theorem requestBound {n : Nat} (g : CNF n) (j : Nat) (a : Bits) (l : j ≤ n)
    (h : a.length ≤ hashBits n (j+1)) :
    PolyAt ((putCNF g []).length+1) 6 2 ((request g j a).length+1) ∧
    (putCNF (encode g (j+1) a) []).length ≤ packetClock.bound (putCNF g []).length := by
  have e : leading (putCNF g []) = n := leadingUnary n _
  have u : j ≤ leading (putCNF g []) := by rw [e]; exact l
  have r : a.length ≤ lengthFor (putCNF g []) j := by
    rw [lengthFor,e,← hashLength]
    exact h
  have p := Nat.succ_pos (putCNF g []).length
  have b : PolyAt ((putCNF g []).length+1) 1 2 a.length := Nat.le_trans r (queryParts u).left
  have t := atDegree p (atUnit (Nat.le_succ (putCNF g []).length)) (show 1 ≤ 2 by decide)
  have v := (queryBounds u r).left
  rw [assembledExact] at v
  rw [requestSize g j a l]
  exact ⟨atPlus (atPlus t (atPlus (atFactor 2 b) (atConst p 2 2))) (atConst p 1 2),v⟩
#print axioms requestSize
#print axioms requestBound
end SatReview.Gen.Hist.VM.Aff
