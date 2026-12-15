import Fill
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {x y : Aux} {xs ys : Signals}
def timesF (x y : Aux) : Flow :=
  joinF (majority x y (inv root)) (majF x y (inv root)) fun a =>
  joinF (majority x (inv y) root) (majF x (inv y) root) fun b =>
  joinF (majority (inv x) y root) (majF (inv x) y root) fun c => majF a b c

def pairsF (f : Aux → Aux → Build Aux 0) (v : Aux → Aux → Flow) (xs ys : Signals) :=
  joinF (eachA (fun x => eachA (f x) ys) xs)
    (eachF (fun x => eachA (f x) ys) (fun x => eachF (f x) (v x) ys) xs) fun _ => skipF

def axisF (address : Signals) : Axis → Flow
  | [] => skipF
  | b :: bs =>
    joinF (fixedTable (address.take b.width) b) (fixedF (address.take b.width) b) fun xs =>
    if bs.isEmpty then skipF else
    joinF (axisRun (address.drop b.width) bs) (axisF (address.drop b.width) bs)
      fun ys => pairsF timesRel timesF xs ys

def terminalsF (address : Signals) : Pairs → Flow
  | [] => skipF
  | (a,b) :: rest =>
    let u := address.take (bitsUsed a)
    let v := (address.drop (bitsUsed a)).take (bitsUsed b)
    let next := address.drop (bitsUsed a + bitsUsed b)
    let gate := fun x y => majority x y root true
    joinF (axisRun u a) (axisF u a) fun xs =>
    joinF (axisRun v b) (axisF v b) fun ys =>
    joinF (pairsOf gate xs ys) (pairsF gate (fun x y => majF x y root) xs ys) fun _ =>
    joinF (terminals next rest) (terminalsF next rest) fun _ => skipF

theorem timesSim (h : Free allNames false i) (a : InScope allNames i x) (b : InScope allNames i y) :
    Sim i (timesRel x y) (timesF x y) := by
  unfold timesRel timesF
  apply bindSim (majSim h a b (z:=inv root) h.anchor)
  intro j ij u hu
  apply bindSim (majSim (h.up ij) (raiseScope a ij) (y:=inv y) (raiseScope b ij)
    (z:=root) (h.up ij).anchor)
  intro k jk v hv
  have ik := Nat.le_trans ij jk
  apply bindSim (majSim (h.up ik) (x:=inv x) (raiseScope a ik) (raiseScope b ik)
    (z:=root) (h.up ik).anchor)
  intro l kl w hw
  exact majSim (h.up (Nat.le_trans ik kl)) (raiseScope hu (Nat.le_trans jk kl))
    (raiseScope hv kl) hw

theorem pairsSim (h : Free allNames false i) (a : InScope allNames i xs) (b : InScope allNames i ys)
    {f : Aux → Aux → Build Aux 0} {v : Aux → Aux → Flow}
    (g : ∀ j, Free allNames false j → ∀ x y, InScope allNames j x → InScope allNames j y → Sim j (f x y) (v x y)) :
    Sim i (pairsOf f xs ys) (pairsF f v xs ys) := by
  unfold pairsOf pairsF
  apply bindSim
  · apply eachSim (F:=sees (Under allNames i)) (ls:=xs) a
    intro x hx j ij
    apply eachSim (F:=sees (Under allNames i)) (ls:=ys) b
    intro y hy k jk
    have ik := Nat.le_trans ij jk
    exact g k (h.up ik) x y (raiseScope (x:=x) hx ik) (raiseScope (x:=y) hy ik)
  · intro j _ rows hr
    exact pureSim (everyJoin (xs:=rows) (f:=sees (Under allNames j)) hr)


theorem axisSim (h : Free allNames false i) (a : InScope allNames i xs) (bs : Axis)
    (shape : completeAxis bs) (space : bitsUsed bs ≤ xs.length) :
    Sim i (axisRun xs bs) (axisF xs bs) := by
  induction bs generalizing xs i with
  | nil => exact pureSim (x:=[root]) ⟨h.anchor,True.intro⟩
  | cons b bs ih =>
    rw [usedCons] at space
    have sz : rowOK b (xs.take b.width) := by
      unfold rowOK
      rw [takeLen xs b.width (Nat.le_trans (Nat.le_add_right _ _) space)]
      exact shape.left
    rw [axisRun,axisF]
    apply bindSim (fixedSim h.anchor.left (taking a b.width) sz)
    intro j ij u hu
    cases bs.isEmpty
    · rw [if_neg (by decide),if_neg (by decide)]
      apply bindSim (ih (h.up ij) (raiseScope (dropping a b.width) ij) shape.right (dropEnough xs space))
      intro k jk v hv
      exact pairsSim (h.up (Nat.le_trans ij jk)) (raiseScope hu jk) hv
        (fun _ e _ _ t r => timesSim e t r)
    · exact pureSim hu

theorem terminalsSim (h : Free allNames false i) (a : InScope allNames i xs) (ps : Pairs)
    (shape : completePairs ps) (space : needs ps ≤ xs.length) :
    Sim i (terminals xs ps) (terminalsF xs ps) := by
  induction ps generalizing xs i with
  | nil => exact pureSim (x:=([] : Signals)) True.intro
  | cons ab ps ih =>
    cases ab with
    | mk u v =>
      rw [needs] at space
      have p : bitsUsed u + bitsUsed v ≤ xs.length :=
        Nat.le_trans (Nat.le_add_right _ _) space
      have pu := takeLen xs (bitsUsed u) (Nat.le_trans (Nat.le_add_right _ _) p)
      have pv := takeLen (xs.drop (bitsUsed u)) (bitsUsed v) (dropEnough xs p)
      rw [terminals,terminalsF]
      apply bindSim (axisSim h (taking a _) u shape.left.left (Nat.le_of_eq pu.symm))
      intro j ij x hx
      apply bindSim (axisSim (h.up ij) (raiseScope (taking (dropping a _) _) ij) v
        shape.left.right (Nat.le_of_eq pv.symm))
      intro k jk y hy
      have ik := Nat.le_trans ij jk
      apply bindSim (pairsSim (h.up ik) (raiseScope hx jk) hy
        (f:=fun x y => majority x y root true) (v:=fun x y => majF x y root) (fun _ e _ _ t r => majSim e t r e.anchor true))
      intro l kl here hh
      have il := Nat.le_trans ik kl
      apply bindSim (ih (h.up il) (raiseScope (dropping a _) il) shape.right (dropEnough xs space))
      intro m lm there ht
      exact pureSim (app (raiseScope hh lm) ht)
#print axioms timesSim
#print axioms pairsSim
#print axioms axisSim
#print axioms terminalsSim
end SatReview.Gen.Hist
