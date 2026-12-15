import SelfReduceSearch
namespace SatReview.Gen.Hist.VM.SelfReduce
open Names Iso
variable {n j L : Nat} {g : CNF n} {s : Node}

theorem casesHas (f : CNF n) : Has f ∨ ¬Has f := by
  apply wordCases n (Sat f)
  · intro v w e
    apply onlyDeclared f
    intro i h
    unfold SatReview.extend
    rw [dif_pos h,dif_pos h]
    exact e _
  intro w
  unfold Sat Accept
  exact Decidable.em _

theorem casesAsk (h : Live g (j+1) s) : satLanguage (query n s) ∨ ¬satLanguage (query n s) := by
  cases h.history with
  | intro f u =>
    let i : Fin n := ⟨j,h.small⟩
    have q : query n s = putCNF (pin f i true) [] := by
      rw [query,h.left,u.left]
      rfl
    rw [q]
    have e := Numbered.languageAt (pin f i true) (width _ _ _ u.right.left)
    exact (casesHas _).elim (fun y => Or.inl (e.mpr y)) (fun y => Or.inr (fun z => y (e.mp z)))

structure Reliable (d : Judge) (S t k : Nat) : Prop where
  safe : ∀ y : Bits, y.length ≤ S → ∀ b : Bits, b.length = t → d y b = true → satLanguage y
  rate : ∀ y : Bits, y.length ≤ S → satLanguage y → k*failures t (d y) ≤ tapes t

theorem error {t k : Nat} {d : Judge} (u : Reliable d (space n L) t k)
    (h : Live g (j+1) s) (l : Fits n L (j+1) s) :
    ∃ mark : Bits → Bool, k*coinTotal t (fun b => bit (mark b)) ≤ tapes t ∧
      ∀ b : Bits, b.length = t → mark b = false →
        Live g j (step n d s b) ∧ Fits n L j (step n d s b) := by
  have a := u.safe _ (queryFits l)
  cases casesAsk h with
  | inl e =>
    refine ⟨fun b => !d (query n s) b,u.rate _ (queryFits l) e,?_⟩
    intro b v r
    refine ⟨advance h _ ⟨a b v,?_⟩,nextFits l _⟩
    intro _
    cases c : d (query n s) b with
    | true => rfl
    | false => dsimp only at r; rw [c] at r; cases r
  | inr e =>
    refine ⟨fun _ => false,?_,?_⟩
    · rw [coinConst t (bit false),show bit false = 0 from rfl,Nat.zero_mul,Nat.mul_zero]
      exact Nat.zero_le _
    intro b v _
    exact ⟨advance h _ ⟨a b v,fun w => False.elim (e w)⟩,nextFits l _⟩

theorem risk {t k : Nat} {d : Judge} (w : Width g) (h : Has g)
    (u : Reliable d (space n (putCNF g []).length) t k) :
    k*failures (n*t) (fun b => valid g (search n t d n (start g) b)) ≤ n*tapes (n*t) := by
  have a := firstLoss (k:=k) (t:=t) (step n d) (valid g)
    (fun i z => Live g i z ∧ Fits n (putCNF g []).length i z)
    (fun _ e => done e.left) (fun _ _ e => error u e.left e.right) n (start g)
    ⟨beginLive g w h,startFits g⟩
  have e := coinEq (n*t) (fun b => bit (!valid g (search n t d n (start g) b)))
    (fun b => bit (!adaptive t (step n d) (valid g) n (start g) b))
    (by intro b _; dsimp only; rw [confirms])
  rw [failures,e]
  exact a
#print axioms casesHas
#print axioms casesAsk
#print axioms error
#print axioms risk
end SatReview.Gen.Hist.VM.SelfReduce
