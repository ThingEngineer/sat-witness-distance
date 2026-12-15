import Run
namespace SatReview.Gen.Names
-- Each physical position can change a signed score by at most two units.
def weigh (f : Wire → Nat) : Bus → Nat
  | [] => 0
  | x :: xs => f x + weigh f xs
def bill (f : Wire → Nat) (rs : Rows) := weigh f (slots rs [])
def treeFee (a : Env) (x : Wire) :=
  if x.plain then 0 else if x.id = 0 then 0 else 2*bit (active a (aux x.id))
def cutFee (a : Env) (j : Nat) (x : Wire) := if x.id < j then treeFee a x else 0
def throughFee (a : Env) (j : Nat) (x : Wire) :=
  if x.id < j then 2*bit (active a (aux x.id)) else 0

theorem weighSlots (f : Wire → Nat) (rs : Rows) (tail : Bus) :
    weigh f (slots rs tail) = bill f rs + weigh f tail := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih =>
    unfold bill at *
    rw [slots,slots]
    repeat rw [weigh]
    rw [ih]
    repeat rw [Nat.add_assoc]

theorem billStep (f : Wire → Nat) (c : Row) (cs : Rows) :
    bill f (c :: cs) = 2*(f c.x + f c.y + f c.z) + bill f cs := by
  unfold bill
  rw [slots,Nat.mul_comm 2,Nat.mul_succ,Nat.mul_one]
  repeat rw [weigh]
  repeat rw [Nat.add_assoc]

theorem billJoin (f : Wire → Nat) (rs ts : Rows) :
    bill f (rs ++ ts) = bill f rs + bill f ts := by
  induction rs with
  | nil => exact (Nat.zero_add _).symm
  | cons c cs ih => rw [List.cons_append,billStep,billStep,ih,← Nat.add_assoc _ (bill f cs) (bill f ts)]

theorem weighZero {S : Zone} {xs : Bus} {f : Wire → Nat}
    (h : sees S xs) (e : ∀ x : Wire, sees S x → f x = 0) : weigh f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [weigh,e x h.left,ih h.right]

theorem billZero {S : Zone} {rs : Rows} {f : Wire → Nat}
    (h : sees S rs) (e : ∀ x : Wire, sees S x → f x = 0) : bill f rs = 0 := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [billStep,e c.x h.left.left,e c.y h.left.right.left,e c.z h.left.right.right,ih h.right]

theorem billEq {S : Zone} {rs : Rows} {f g : Wire → Nat}
    (h : sees S rs) (e : ∀ x : Wire, sees S x → f x = g x) : bill f rs = bill g rs := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [billStep,billStep,e c.x h.left.left,e c.y h.left.right.left,
        e c.z h.left.right.right,ih h.right]

theorem splitBill {S : Zone} {rs : Rows} {f g u : Wire → Nat}
    (h : sees S rs) (e : ∀ x : Wire, sees S x → f x = g x + u x) :
    bill f rs = bill g rs + bill u rs := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [billStep,billStep,billStep,e c.x h.left.left,e c.y h.left.right.left,
        e c.z h.left.right.right,ih h.right,swapPair (g c.x),swapPair (g c.x + g c.y),
        Nat.mul_add,swapPair]

theorem throughStep (a : Env) (j : Nat) (x : Wire) :
    throughFee a (j+1) x = throughFee a j x + hit j x.id * (2*bit (active a (aux j))) := by
  unfold throughFee
  cases Nat.lt_or_ge x.id j with
  | inl lt =>
    rw [if_pos (Nat.lt_trans lt (Nat.lt_succ_self _)),if_pos lt,
      noHit _ _ (fun e => Nat.lt_irrefl _ (e ▸ lt)),Nat.zero_mul,Nat.add_zero]
  | inr ge =>
    rw [if_neg (fun l => Nat.not_le_of_gt l ge)]
    cases Nat.lt_or_ge j x.id with
    | inl lt =>
      rw [if_neg (fun l => Nat.not_le_of_gt l lt),
        noHit _ _ (fun e => Nat.lt_irrefl _ (e ▸ lt)),Nat.zero_mul]
    | inr le =>
      rw [Nat.le_antisymm le ge,if_pos (Nat.lt_succ_self _),yesHit,Nat.one_mul,Nat.zero_add]

theorem byHits (j n : Nat) (rs : Rows) :
    bill (fun x => hit j x.id * (2*n)) rs = 4*occ j rs*n := by
  induction rs with
  | nil =>
    rw [occ,Nat.mul_zero,Nat.zero_mul]
    rfl
  | cons c cs ih =>
    rw [billStep,ih,occ,Nat.mul_add 4,Rank.addProduct]
    unfold chargeRow
    rw [← Rank.addProduct,← Rank.addProduct,Nat.mul_comm _ (2*n),← Rank.reassoc,
      ← Rank.reassoc, Rank.reassoc (2*2),Nat.mul_comm n,← Rank.reassoc (2*2)]

theorem throughBill (a : Env) (rs : Rows) (j : Nat) :
    bill (throughFee a j) rs = flipBill a rs j := by
  have anyRows : sees (fun _ _ => True) rs := by
    induction rs with
    | nil => exact True.intro
    | cons _ _ ih => exact ⟨⟨True.intro,True.intro,True.intro⟩,ih⟩
  induction j with
  | zero =>
    apply billZero (f:=throughFee a 0) anyRows
    intro x _
    exact if_neg (Nat.not_lt_zero _)
  | succ j ih =>
    rw [splitBill (f:=throughFee a (j+1)) (g:=throughFee a j)
      (u:=fun x => hit j x.id * (2*bit (active a (aux j))))
      anyRows (fun x _ => throughStep a j x),byHits,ih,flipBill]
#print axioms weighSlots
#print axioms billStep
#print axioms billJoin
#print axioms weighZero
#print axioms billZero
#print axioms billEq
#print axioms splitBill
#print axioms throughStep
#print axioms byHits
#print axioms throughBill
end SatReview.Gen.Names
