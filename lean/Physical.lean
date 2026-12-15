import Slots
namespace SatReview.Gen

variable {n : Nat}

-- The kth record uses consecutive positions 6k,...,6k+5.
def external (n : Nat) : (rs : Rows) → (j : Nat) → j + 6*rs.length ≤ n → CNF n
  | [], _, _ => []
  | c :: cs, j, bound =>
    have step : j+6 + 6*cs.length ≤ n := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc] at bound
      exact bound
    have h6 := Nat.le_trans (Nat.le_add_right (j+6) _) step
    have h5 := Nat.le_of_succ_le h6
    have h4 := Nat.le_of_succ_le h5
    have h3 := Nat.le_of_succ_le h4
    have h2 := Nat.le_of_succ_le h3
    have h1 := Nat.le_of_succ_le h2
    [⟨⟨j,h1⟩,c.x.pos⟩,⟨⟨j+1,h2⟩,c.y.pos⟩,⟨⟨j+2,h3⟩,c.z.pos⟩] ::
    [⟨⟨j+3,h4⟩,c.x.pos⟩,⟨⟨j+4,h5⟩,c.y.pos⟩,⟨⟨j+5,h6⟩,c.z.pos⟩] ::
    external n cs (j+6) step

theorem externalLength (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n) :
    (external n rs j h).length = 2*rs.length := by
  induction rs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    rw [external,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ]

-- Generate all physical indices in ascending order without casts.
def indices (n : Nat) : (k : Nat) → k ≤ n → List (Fin n) → List (Fin n)
  | 0, _, tail => tail
  | j+1, h, tail => indices n j (Nat.le_of_succ_le h) (⟨j,h⟩ :: tail)

theorem indicesLength (k : Nat) (h : k ≤ n) (tail : List (Fin n)) :
    (indices n k h tail).length = k + tail.length := by
  induction k generalizing tail with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    rw [indices,ih,List.length_cons,Nat.succ_add,Nat.add_succ]

-- Group by owner, ignoring polarity. Keep plain and auxiliary names distinct.
def key (x : Wire) := 2*x.id + bit x.plain
def room (xs : Bus) := xs.foldl (fun a x => Nat.max a (key x + 1)) 0
def buckets (xs : Bus) : List (List (Fin xs.length)) :=
  let idx := indices xs.length xs.length (Nat.le_refl _) []
  let init : Array (List (Fin xs.length)) := Array.mkArray (room xs) []
  let grouped := (xs.zip idx).foldl (fun a xi =>
    a.modify (key xi.fst) (fun bucket => xi.snd :: bucket)) init
  grouped.toList

def circle (a b : Fin n) : List (Fin n) → CNF n
  | [] => []
  | z :: rest =>
    [⟨a,false⟩,⟨b,true⟩,⟨z,true⟩] ::
    [⟨a,false⟩,⟨b,true⟩,⟨z,false⟩] :: circle b z rest

def internal (xs : List (Fin n)) : CNF n :=
  match xs.reverse with
  | a :: b :: rest => circle a b (rest ++ [a,b])
  | _ => []

theorem circleLength (x y : Fin n) (zs : List (Fin n)) :
    (circle x y zs).length = 2*zs.length := by
  induction zs generalizing x y with
  | nil => rfl
  | cons z zs ih =>
    rw [circle,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ]

def allCycles (xs : Bus) : CNF xs.length := ((buckets xs).map internal).join

theorem fit (rs : Rows) (ts : Signals) :
    0 + 6*rs.length ≤ (slots rs (spares ts)).length := by
  rw [Nat.zero_add,slotLength]
  exact Nat.le_add_right _ _

def formula (d : Input) : CNF (owners d).length :=
  external (owners d).length (record d).rows 0 (fit (record d).rows (record d).value)
    ++ allCycles (owners d)

theorem totalPositions (d : Input) :
    (owners d).length = 6*(record d).rows.length + (record d).value.length + sigma (record d).value := by
  unfold owners
  rw [slotLength,sparesLength,Nat.add_assoc]

theorem spareChoice (ts : Signals) : sigma ts = 0 ∨ sigma ts = 1 := by
  unfold sigma
  cases odd ts <;> decide

theorem oddWidth (d : Input) : ∃ k, (owners d).length = k+k+1 :=
  oddSlots (record d).rows (record d).value

#print axioms externalLength
#print axioms indicesLength
#print axioms circleLength
#print axioms fit
#print axioms totalPositions
#print axioms spareChoice
#print axioms oddWidth
end SatReview.Gen

