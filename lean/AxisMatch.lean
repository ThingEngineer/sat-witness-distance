import TermIndex
namespace SatReview.Gen.Hist
open Names
variable {a b : Env} {xs : Signals} {i : Nat} {bs : Axis}

def wireAt (a : Env) (xs : Signals) (u : Nat) := av a (xs.getD u root)
def matchesAxis (a b : Env) (i : Nat) (xs : Signals) (bs : Axis) :=
  let t := axisRun xs bs i
  (∀ k, i ≤ k → k < t.next → a k = b k) ∧
  (∀ j, wireAt a t.value j = wireAt b t.value j)

theorem isolatedAxis (pos : 0 < i) (anchor : a 0 = b 0)
    (inputs : InScope (equalAt a b) i xs) (ok : completeAxis bs)
    (space : bitsUsed bs ≤ xs.length)
    (ha : valid a (axisRun xs bs i).rows) (hb : valid b (axisRun xs bs i).rows) :
    matchesAxis a b i xs bs := by
  let S : Zone := fun k _ => a k = b k ∨ i ≤ k
  have h : Free S false i := ⟨⟨pos,Or.inl anchor⟩,fun _ e => Or.inr e⟩
  have all : InScope allNames i xs := View.move (S:=Under (equalAt a b) i)
    (T:=Under allNames i) (fun _ _ e => ⟨e.left,True.intro⟩) inputs
  have sub : InScope S i xs := View.move (S:=Under (equalAt a b) i)
    (T:=Under S i) (fun _ _ e => ⟨e.left,Or.inl e.right⟩) inputs
  have r := axisScope h sub bs
  let v : Env := fun k => if k < i then b k else a k
  have same : ∀ k t, S k t → a k = v k := by
    intro k _ e
    cases Nat.lt_or_ge k i with
    | inl l => exact (e.elim id (fun g => False.elim (Nat.not_le_of_gt l g))).trans (if_pos l).symm
    | inr g => exact (if_neg (fun lt => Nat.not_le_of_gt lt g)).symm
  have eq := (axisDet (available pos false) all bs ok space).unique b v hb
    (scopeCongr r.rows same ha) (fun _ lt => if_pos lt)
  constructor
  · intro k ge lt
    exact (same k false (Or.inr ge)).trans (eq k lt)
  · intro j
    let x := (axisRun xs bs i).value.getD j root
    have hx := inside r.out j (d:=root) (h.up r.grows).anchor
    have e : a x.id = b x.id := (same _ false hx.right).trans (eq _ hx.left)
    have q : av a x = av b x := by unfold av readW liftA; dsimp only; rw [e]
    exact q

#print axioms isolatedAxis
end SatReview.Gen.Hist
