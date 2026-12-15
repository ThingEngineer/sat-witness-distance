import Flow
namespace SatReview.Gen.Hist
open Names
variable {i : Nat} {xs ys : Signals} {α β : Type}
def eachF (p : α → Build β 0) (u : α → Flow) : List α → Flow
  | [] => skipF
  | x :: xs => joinF (p x) (u x) fun _ =>
      joinF (eachA p xs) (eachF p u xs) fun _ => skipF

theorem eachSim [View β] {F : α → Prop} {p : α → Build β 0} {u : α → Flow} {ls : List α}
    (h : Every F ls) (f : ∀ x, F x → ∀ j, i ≤ j → Sim j (p x) (u x)) :
    Sim i (eachA p ls) (eachF p u ls) := by
  induction ls generalizing i with
  | nil => exact pureSim True.intro
  | cons x xs ih =>
    rw [eachA,eachF]
    apply bindSim (f x h.left i (Nat.le_refl _))
    intro j ij a ha
    apply bindSim (ih (i:=j) h.right (fun y hy k jk => f y hy k (Nat.le_trans ij jk)))
    intro k jk b hb
    exact pureSim ⟨raiseScope ha jk,hb⟩

def andF (p : Build Aux 0) (v : Flow) : Signals → Flow
  | [] => v
  | y :: ys => andF (seqB p (fun z => majority z y (inv root)))
      (joinF p v (fun z => majF z y (inv root))) ys

def indicatorF : Signals → Flow
  | [] => skipF
  | x :: ys => andF (done x) skipF ys

theorem indSim (pos : 0 < i) (h : InScope allNames i xs) :
    Sim i (indicator xs) (indicatorF xs) := by
  have f (ys : Signals) (e : InScope allNames i ys) (p : Build Aux 0) (v : Flow)
      (hp : Sim i p v) : Sim i (foldAnd p ys) (andF p v ys) := by
    induction ys generalizing p v with
    | nil => exact hp
    | cons y ys ih =>
      rw [andF]
      apply ih e.right (seqB p (fun z => majority z y (inv root)))
      apply bindSim hp
      intro j ij z hz
      have u := available (Nat.lt_of_lt_of_le pos ij) false
      exact majSim u hz (raiseScope (x:=y) e.left ij) (z:=inv root) u.anchor
  cases xs with
  | nil => exact pureSim (x:=root) ⟨pos,True.intro⟩
  | cons x xs => exact f xs h.right (done x) skipF (pureSim h.left)

def rowF (xs : Signals) (iy : Nat × List Bool) :=
  joinF (indicator (signsFor xs iy.fst)) (indicatorF (signsFor xs iy.fst)) (fun _ => skipF)

theorem rowSim (pos : 0 < i) (hx : InScope allNames i xs)
    (hy : InScope allNames i ys) (iy : Nat × List Bool) :
    Sim i (emitRow xs ys iy) (rowF xs iy) := by
  unfold emitRow rowF
  apply bindSim (indSim pos (signScope hx iy.fst))
  intro j ij ind hi
  refine ⟨writeRun ((available pos false).up ij) (raiseScope hy ij) hi iy.snd,?_⟩
  intro a b e _
  rw [(writesExact a ys iy.snd ind j).left]
  exact e

def matrixF (xs ys : Signals) (b : Block) :=
  joinF (eachA (emitRow xs ys) b.rows.enum)
    (eachF (emitRow xs ys) (rowF xs) b.rows.enum) (fun _ => skipF)

theorem matrixSim (pos : 0 < i) (hx : InScope allNames i xs)
    (hy : InScope allNames i ys) (b : Block) : Sim i (matrix xs ys b) (matrixF xs ys b) := by
  unfold matrix forA matrixF
  apply bindSim
  · apply eachSim (F:=fun _ => True)
    · generalize b.rows.enum = ls
      induction ls with
      | nil => exact True.intro
      | cons _ _ ih => exact ⟨True.intro,ih⟩
    · intro iy _ j ij
      exact rowSim (Nat.lt_of_lt_of_le pos ij) (raiseScope hx ij) (raiseScope hy ij) iy
  · intro j _ _ _
    exact pureSim True.intro

#print axioms eachSim
#print axioms indSim
#print axioms rowSim
#print axioms matrixSim
end SatReview.Gen.Hist
