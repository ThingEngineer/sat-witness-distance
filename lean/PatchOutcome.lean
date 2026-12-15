import PatchDirect
namespace SatReview.Gen.Hist.VM.Patch
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def select (y z : Bits) :=
  match y with
  | true::w => w
  | _ => z
def answer (m : Program) (L : Nat) (x b : Bits) :=
  Patch.select (Direct.report L x) (run m x b).snd

theorem allGood (E : Bits → Prop) (h : ∀ b, E b) (t : Nat) : Tally t E (tapes t) := by
  induction t generalizing E with
  | zero => exact Or.inl ⟨h [],rfl⟩
  | succ t ih =>
    exact ⟨_,_,ih (fun b => E (false::b)) (fun _ => h _),
      ih (fun b => E (true::b)) (fun _ => h _),rfl⟩

theorem result (m : Program) (L : Nat) {n : Nat} (g : CNF n) (w : Width g) (a : Has g)
    (u : L ≤ n → AtLeast 2 3 (fuel m (putCNF g []))
      (fun b => Close Half g (output m (putCNF g []) b n))) :
    AtLeast 2 3 (fuel m (putCNF g []))
      (fun b => Close Half g (SelfReduce.word n (answer m L (putCNF g []) b))) := by
  cases e : Selector.choose L (putCNF g []) with
  | true =>
    unfold answer Direct.report
    rw [if_pos e]
    exact u (cutoff g e)
  | false =>
    cases solved g w a L e with
    | intro y p =>
      refine ⟨tapes _,allGood _ ?_ _,Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)⟩
      intro b
      unfold answer
      rw [p.left]
      exact SelfReduce.near g y p.right
#print axioms allGood
#print axioms result
end SatReview.Gen.Hist.VM.Patch
