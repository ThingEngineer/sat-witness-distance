import QueryFilter
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
variable {n : Nat}
def keyAt (i : Fin n) := digits (i.val+1) (i.val+1)
theorem keyMember (c : Clause n) (i : Fin n) (e : keyAt i = path c) :
    containsVar i c = true := by
  have u := congrArg Selector.val e
  unfold path keyAt at u
  rw [digitsVal (Nat.le_refl _),digitsVal (Nat.le_refl _)] at u
  clear e
  induction c with
  | nil => cases u
  | cons x c ih =>
    rw [top] at u
    dsimp only at u
    cases Nat.lt_or_ge (top c) (x.idx.val+1) with
    | inl l =>
      rw [if_neg (Nat.not_le_of_gt l)] at u
      have h := indexEq _ _ (Nat.succ.inj u)
      rw [containsVar,h,hitSelf]; rfl
    | inr l =>
      rw [if_pos l] at u
      rw [containsVar,ih u]
      cases (x.idx.val == i.val) <;> rfl

theorem occupancy (g : CNF n) (i : Fin n) :
    (bucket (keyAt i) (indexed g).snd).length ≤ degree i g := by
  induction g with
  | nil => rw [indexed]; dsimp only; rw [vacant]; exact Nat.le_refl _
  | cons c g ih =>
    have w := Nat.le_trans ih (Nat.le_add_left _ (bit (containsVar i c)))
    rw [indexed,degree]
    dsimp only
    cases z : duplicateOf c (bucket (path c) (indexed g).snd) with
    | true => rw [if_pos rfl]; exact w
    | false =>
      rw [if_neg (by decide : ¬ false = true)]
      dsimp only
      cases decEq (keyAt i) (path c) with
      | isFalse e => rw [offKey _ _ _ _ e]; exact w
      | isTrue e =>
        rw [e,atKey,List.length_cons,keyMember c i e,Nat.add_comm]
        rw [e] at ih
        exact Nat.succ_le_succ ih

theorem seven (q : Input) (i : Fin (owners q).length) :
    (bucket (keyAt i) (indexed (formula q)).snd).length ≤ 7 :=
  Nat.le_trans (occupancy _ _) (sixOrSeven q i).right
#print axioms keyMember
#print axioms occupancy
#print axioms seven
end SatReview.Gen.Hist.VM.Query
