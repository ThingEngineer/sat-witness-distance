import SixEach
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {S : Zone} {x : Aux} {xs ys : Signals}

theorem termRowRun (h : Free S false i) (a : InScope S i x) (b : InScope S i ys) :
    Run S i (eachA (term x) ys) := by
  apply eachRun (xs:=ys) (F:=sees (Under S i)) b
  intro y hy j ij
  exact majRun (h.up ij) (raiseScope a ij) (raiseScope (x:=y) hy ij) (h.up ij).anchor true

theorem termRowSix (pos : 0 < i) (a : InScope allNames i x) (b : InScope allNames i ys) :
    let c := eachA (term x) ys i
    Six i c.next c.rows c.value := by
  apply eachSix (p:=term x) (flat:=fun t => [t]) (collect:=id) rfl (fun _ _ => rfl) b
  · intro y hy j ij
    have h := (available pos false).up ij
    exact majRun h (raiseScope a ij) (raiseScope hy ij) h.anchor true
  · intro y hy j k ik kj
    have h := missFree pos ik kj
    have e := Nat.le_trans ik (Nat.le_of_lt kj)
    exact majRun h (missScope a ik e) (missScope hy ik e) h.anchor true
  · intro y hy j ij
    exact termSix (Nat.lt_of_lt_of_le pos ij) (raiseScope a ij) (raiseScope hy ij)

theorem termRun (h : Free S false i) (a : InScope S i xs) (b : InScope S i ys) :
    Run S i (pairsOf term xs ys) :=
  pairsRun h a b (fun _ g _ _ u v => majRun g u v g.anchor true)

theorem pairSix (pos : 0 < i) (a : InScope allNames i xs) (b : InScope allNames i ys) :
    let c := pairsOf term xs ys i
    Six i c.next c.rows c.value := by
  let p := fun x => eachA (term x) ys
  have s : Six i (eachA p xs i).next (eachA p xs i).rows (eachA p xs i).value.join := by
    apply eachSix (p:=p) (flat:=id) (collect:=List.join) rfl (fun _ _ => rfl) a
    · intro x hx j ij
      exact termRowRun ((available pos false).up ij) (raiseScope hx ij) (raiseScope b ij)
    · intro x hx j k ik kj
      have e := Nat.le_trans ik (Nat.le_of_lt kj)
      exact termRowRun (missFree pos ik kj) (missScope hx ik e) (missScope b ik e)
    · intro x hx j ij
      exact termRowSix (Nat.lt_of_lt_of_le pos ij) (raiseScope hx ij) (raiseScope b ij)
  intro c k ne
  have e := s k ne
  refine ⟨e.left,e.right.left,e.right.right.left,?_⟩
  exact (occNil k (eachA p xs i).rows).trans e.right.right.right

#print axioms termRowRun
#print axioms termRowSix
#print axioms termRun
#print axioms pairSix
end SatReview.Gen.Hist
