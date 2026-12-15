import JoinRoles
namespace SatReview.Gen.Hist
open Names
variable {n : Nat} {i : Fin n} {A : Type}

theorem joinInside {x : A} {xs : List A} {ys : List (List A)}
    (p : x ∈ xs) (t : xs ∈ ys) : x ∈ ys.join := by
  induction ys with
  | nil => cases t
  | cons a ys ih =>
    rw [List.join]
    apply (onEither _ _ _).mpr
    cases t with
    | head => exact Or.inl p
    | tail _ h => exact Or.inr (ih h)

theorem coveredPosition (xs : Bus) (j : Fin xs.length) : j ∈ (buckets xs).join := by
  let a := groupArray xs
  let k := ownerKey xs j
  have z : j ∈ bucket a k := (bucketExact xs k j).mpr rfl
  have size : k < a.size := by
    cases Nat.lt_or_ge k a.size with
    | inl l => exact l
    | inr l =>
      rw [bucket,getFar a.data k l] at z
      cases z
  exact joinInside z (extractBucket _ _ size)

def freq (i : Fin n) : Group n → Nat
  | [] => 0
  | j::xs => bit (j.val == i.val) + freq i xs

theorem hitSelf (x : Nat) : (x == x) = true := by
  induction x with
  | zero => rfl
  | succ _ ih => exact ih
theorem misses {j : Fin n} (e : j ≠ i) : (j.val == i.val) = false := by
  cases h : (j.val == i.val) with
  | false => rfl
  | true => exact False.elim (e (indexEq j i (Nat.eq_of_beq_eq_true h)))

theorem freqZero {xs : Group n} (l : i ∈ xs → False) : freq i xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h : a ≠ i := fun e => l (by rw [← e]; exact List.Mem.head _)
    rw [freq,misses h,ih (fun p => l (List.Mem.tail _ p))]
    rfl

theorem freqOne {xs : Group n} (s : simpleList xs) (l : i ∈ xs) : freq i xs = 1 := by
  induction xs with
  | nil => cases l
  | cons a xs ih =>
    cases l with
    | head =>
      rw [freq,hitSelf,freqZero s.left]
      rfl
    | tail _ t =>
      have e : a ≠ i := fun h => s.left (by rw [h]; exact t)
      rw [freq,misses e,ih s.right t]
      rfl

theorem indicatorTriple (i a b c : Fin n) (x y z : Bool)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    bit (containsVar i [⟨a,x⟩,⟨b,y⟩,⟨c,z⟩]) =
      bit (a.val == i.val) + bit (b.val == i.val) + bit (c.val == i.val) := by
  repeat rw [containsVar]
  cases decEq a i with
  | isTrue e =>
    cases e
    rw [hitSelf,misses (Ne.symm h.left),misses (Ne.symm h.right.left)]
    rfl
  | isFalse e =>
    rw [misses e]
    cases decEq b i with
    | isTrue t =>
      cases t
      rw [hitSelf,misses (Ne.symm h.right.right)]
      rfl
    | isFalse t =>
      rw [misses t]
      cases (c.val == i.val) <;> rfl

theorem roleAdd (a b c x y z : Nat) :
    (a+b+c)+((a+b+c)+2*(x+y+z)) = 2*((a+x)+(b+y)+(c+z)) := by
  rw [← Nat.add_assoc,← twiceN,← Nat.mul_add]
  rw [Nat.add_assoc a b c,Nat.add_assoc x y z,Nat.add_assoc a x,
    Nat.add_assoc a (b+c),Nat.add_left_comm (b+c) x,Nat.add_assoc b c,
    Nat.add_left_comm c y]
  repeat rw [Nat.add_assoc]

theorem pairedDegree {g : CNF n} {xs ys zs : Group n} (p : Paired n g xs ys zs)
    (t : trueTriples g) (i : Fin n) :
    degree i g = 2*(freq i xs + freq i ys + freq i zs) := by
  induction p with
  | nil => rfl
  | @add g xs ys zs a b c _ ih =>
    have h : a ≠ b ∧ a ≠ c ∧ b ≠ c := tripleFront (t _ (List.Mem.head _))
    have u := ih (fun x hx => t x (List.Mem.tail _ (List.Mem.tail _ hx)))
    rw [degree,degree,u,arc,arc,indicatorTriple _ _ _ _ _ _ _ h,
      indicatorTriple _ _ _ _ _ _ _ h,freq,freq,freq,roleAdd]
#print axioms joinInside
#print axioms coveredPosition
#print axioms hitSelf
#print axioms misses
#print axioms freqZero
#print axioms freqOne
#print axioms indicatorTriple
#print axioms roleAdd
#print axioms pairedDegree
end SatReview.Gen.Hist
