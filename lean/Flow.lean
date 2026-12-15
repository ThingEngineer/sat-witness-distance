import OracleLoop
namespace SatReview.Gen.Hist
open Names
structure Cells where
  read : Env
abbrev Flow := Nat → Env → Cells
def skipF : Flow := fun _ a => ⟨a⟩
def setF (f : Env → Bool) : Flow := fun i a =>
  let v := f a
  ⟨install a i (fun _ => v)⟩
def joinF {α : Type} {k : Nat} (c : Build α k) (p : Flow) (q : α → Flow) : Flow :=
  fun i a => let t := c i; q t.value t.next (p i a).read

variable {α β : Type} {i k l : Nat}
structure Sim [View α] (i : Nat) (c : Build α k) (p : Flow) : Prop where
  run : Run allNames i c
  agree : ∀ a b, preserve a b i → valid a (c i).rows → preserve a (p i b).read (c i).next

theorem pureSim [View α] {x : α} (h : InScope allNames i x) : Sim i (done x) skipF :=
  ⟨pureRun h,fun _ _ e _ => e⟩

theorem composeSim [View α] [View β] {c : Build α k} {f : α → Build β l}
    {p : Flow} {q : α → Flow} (u : Sim i c p)
    (v : Sim (c i).next (f (c i).value) (q (c i).value)) :
    Sim i (seqB c f) (joinF c p q) := by
  have g := v.run
  refine ⟨⟨Nat.le_trans u.run.grows g.grows,app (raiseScope u.run.rows g.grows) g.rows,g.out⟩,?_⟩
  intro a b e h
  have t := (validSeq a c f i).mp h
  exact v.agree _ _ (u.agree _ _ e t.left) t.right

theorem bindSim [View α] [View β] {c : Build α k} {f : α → Build β l}
    {p : Flow} {q : α → Flow} (u : Sim i c p)
    (v : ∀ j, i ≤ j → ∀ x, InScope allNames j x → Sim j (f x) (q x)) :
    Sim i (seqB c f) (joinF c p q) :=
  composeSim (q:=q) u (v _ u.run.grows _ u.run.out)

theorem oneSim [View α] {c : Build α k}
    (r : Run allNames i c) (e : (c i).next = i+1) (f : Env → Bool)
    (old : ∀ a b, preserve a b i → f b = f a)
    (value : ∀ a, valid a (c i).rows → a i = f a) : Sim i c (setF f) := by
  refine ⟨r,?_⟩
  intro a b h u
  rw [e]
  apply keepNext
  · exact fun j hj => (if_pos hj).trans (h j hj)
  · exact (installed b i (fun _ => f b) 0).trans ((old a b h).trans (value a u).symm)

def majF (x y z : Aux) := setF (fun a => maj (av a x) (av a y) (av a z))

theorem majSim (h : Free allNames false i) {x y z : Aux}
    (hx : InScope allNames i x) (hy : InScope allNames i y)
    (hz : InScope allNames i z) (term : Bool := false) :
    Sim i (majority x y z term) (majF x y z) := by
  apply oneSim (majRun h hx hy hz term) (by cases term <;> rfl)
  · intro u v e
    rw [sameAux _ _ _ x e hx.left,sameAux _ _ _ y e hy.left,sameAux _ _ _ z e hz.left]
  · intro a
    have m := majorityTruth a x y z term i
    rw [auxRead] at m
    exact m.mp

def convertF (w : Wire) := setF (fun a => !xor2 (av a root) (readW a w))
theorem convertSim (h : Free allNames false i) {w : Wire} (a : InScope allNames i w) :
    Sim i (convert w) (convertF w) := by
  apply oneSim (convertRun h a) rfl
  · intro u v e
    rw [sameAux u v i root e h.anchor.left,oldWire u v i e w a.left]
  · exact fun v => (convertValue v w i).mp

#print axioms pureSim
#print axioms composeSim
#print axioms bindSim
#print axioms oneSim
#print axioms majSim
#print axioms convertSim
end SatReview.Gen.Hist
