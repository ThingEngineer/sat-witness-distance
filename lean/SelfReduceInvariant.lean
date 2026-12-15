import SelfReduceUnit
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
structure Node where
  left : Nat
  rest : Bits
  answer : Bits

variable {n : Nat}
def start (g : CNF n) : Node := ⟨n,body g,[]⟩
def query (n : Nat) (s : Node) := unary n (SelfReduce.unit (s.left-1) true s.rest)
def next (s : Node) (v : Bool) : Node :=
  ⟨s.left-1,SelfReduce.unit (s.left-1) v s.rest,v::s.answer⟩
def valid (g : CNF n) (s : Node) := eval (readBit s.answer) g

structure Live (g : CNF n) (j : Nat) (s : Node) : Prop where
  left : s.left = j
  small : j ≤ n
  history : ∃ f : CNF n, s.rest = body f ∧ Width f ∧ Has f ∧
    ∀ a, Accept f a → Accept g a ∧ ∀ i, j+i < n → readBit s.answer i = a (j+i)

theorem beginLive (g : CNF n) (w : Width g) (h : Has g) : Live g n (start g) := by
  refine ⟨rfl,Nat.le_refl _,g,rfl,w,h,?_⟩
  intro a l
  exact ⟨l,fun i u => False.elim (Nat.not_le_of_gt u (Nat.le_add_right _ _))⟩

theorem advance {g : CNF n} {s : Node} {j : Nat} (l : Live g (j+1) s) (v : Bool)
    (e : v = true ↔ satLanguage (query n s)) :
    Live g j (SelfReduce.next s v) := by
  let i : Fin n := ⟨j,l.small⟩
  have h : s.left-1 = j := by rw [l.left]; rfl
  cases l.history with
  | intro f u =>
    have q : query n s = putCNF (pin f i true) [] := by
      rw [query,h,u.left]
      rfl
    rw [q] at e
    have b := Iff.trans e ( Numbered.languageAt (pin f i true) (width _ _ _ u.right.left))
    refine ⟨h,Nat.le_trans (Nat.le_succ _) l.small,pin f i v,?_,width _ _ _ u.right.left,
      choose _ _ u.right.right.left _ b,?_⟩
    · unfold SelfReduce.next
      dsimp only
      rw [h,u.left]
      rfl
    intro a z
    have t := (agree _ _ _ _).mp z
    have d := u.right.right.right a t.right
    refine ⟨d.left,?_⟩
    intro k lt
    cases k with
    | zero => exact t.left.symm
    | succ k =>
      rw [Nat.add_succ,← Nat.succ_add] at lt
      rw [Nat.add_succ,← Nat.succ_add]
      exact d.right k lt
#print axioms beginLive
#print axioms advance
end SatReview.Gen.Hist.VM.SelfReduce
