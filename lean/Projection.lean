import Physical
import Extension
namespace SatReview.Gen
variable {n : Nat}

def exactlyThree (g : CNF n) := ∀ c, c ∈ g → c.length = 3
theorem emptyThree : exactlyThree ([] : CNF n) := by
  intro c hc
  cases hc

theorem addThree (x y z : Lit n) (cs : CNF n) (h : exactlyThree cs) :
    exactlyThree ([x,y,z] :: cs) := by
  intro c hc
  cases hc with
  | head => rfl
  | tail _ ht => exact h c ht

theorem concatThree (xs ys : CNF n) (hx : exactlyThree xs) (hy : exactlyThree ys) :
    exactlyThree (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons c cs ih =>
    intro d hd
    rw [List.cons_append] at hd
    cases hd with
    | head => exact hx c (List.Mem.head _)
    | tail _ ht => exact ih (fun x h => hx x (List.Mem.tail _ h)) d ht

theorem outerThree (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n) :
    exactlyThree (external n rs j h) := by
  induction rs generalizing j with
  | nil => exact emptyThree
  | cons c cs ih =>
    rw [external]
    apply addThree
    apply addThree
    exact ih _ _

theorem circleThree (x y : Fin n) (zs : List (Fin n)) : exactlyThree (circle x y zs) := by
  induction zs generalizing x y with
  | nil => exact emptyThree
  | cons z zs ih =>
    rw [circle]
    apply addThree
    apply addThree
    exact ih _ _

theorem cycleThree (xs : List (Fin n)) : exactlyThree (internal xs) := by
  unfold internal
  cases xs.reverse with
  | nil => exact emptyThree
  | cons x xs =>
    cases xs with
    | nil => exact emptyThree
    | cons y ys => exact circleThree _ _ _

theorem groupsThree (gs : List (List (Fin n))) :
    exactlyThree ((gs.map internal).join) := by
  induction gs with
  | nil => exact emptyThree
  | cons g gs ih => exact concatThree _ _ (cycleThree g) ih

theorem compiledThree (d : Input) : exactlyThree (formula d) :=
  concatThree _ _ (outerThree _ _ _) (groupsThree (buckets (owners d)))

theorem compiledWidth (d : Input) : Width (formula d) := by
  intro c hc
  rw [compiledThree d c hc]
  exact Nat.le_refl _

-- Occurrence polarity changes the literal, never the value of the physical bit.
def lifted (a : Env) (xs : Bus) : Env := fun j => a (xs.getD j R).id

def agrees (a v : Env) (xs : Bus) (j : Nat) :=
  ∀ k, v (j+k) = lifted a xs k

theorem skipCopies (a v : Env) (c : Row) (rs : Rows) (tail : Bus) (j : Nat)
    (h : agrees a v (slots (c :: rs) tail) j) :
    agrees a v (slots rs tail) (j+6) := by
  intro k
  rw [Nat.add_assoc, Nat.add_comm 6 k,h]
  rfl

theorem literalTriple (a v : Env) (x y z : Wire) (u t w : Fin n)
    (hx : v u.val = a x.id) (hy : v t.val = a y.id) (hz : v w.val = a z.id) :
    clauseEval v [⟨u,x.pos⟩,⟨t,y.pos⟩,⟨w,z.pos⟩] = value a ⟨x,y,z⟩ := by
  rw [clauseEval,clauseEval,clauseEval,clauseEval,hx,hy,hz]
  unfold value readW
  cases a x.id == x.pos <;> cases a y.id == y.pos <;> cases a z.id == z.pos <;> rfl

theorem twoRows (a : Bool) (b : Bool) :
    ((a && (a && b)) = true) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem projection (a v : Env) (rs : Rows) (tail : Bus) (j : Nat)
    (h : j+6*rs.length ≤ n) (hv : agrees a v (slots rs tail) j) :
    eval v (external n rs j h) = true ↔ valid a rs := by
  induction rs generalizing j with
  | nil => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | cons c cs ih =>
    have step : j+6+6*cs.length ≤ n := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc] at h
      exact h
    have eq := ih (j+6) step (skipCopies a v c cs tail j hv)
    rw [external,eval,eval]
    have h6 := Nat.le_trans (Nat.le_add_right (j+6) _) step
    have h5 := Nat.le_of_succ_le h6
    have h4 := Nat.le_of_succ_le h5
    have h3 := Nat.le_of_succ_le h4
    have h2 := Nat.le_of_succ_le h3
    have h1 := Nat.le_of_succ_le h2
    rw [literalTriple a v c.x c.y c.z ⟨j,h1⟩ ⟨j+1,h2⟩ ⟨j+2,h3⟩ (hv 0) (hv 1) (hv 2),
        literalTriple a v c.x c.y c.z ⟨j+3,h4⟩ ⟨j+4,h5⟩ ⟨j+5,h6⟩ (hv 3) (hv 4) (hv 5)]
    apply Iff.trans (twoRows _ _)
    exact ⟨fun p => ⟨p.left,eq.mp p.right⟩,fun p => ⟨p.left,eq.mpr p.right⟩⟩

theorem externalExact (d : Input) (a : Env) :
    Accept (external (owners d).length (record d).rows 0
      (fit (record d).rows (record d).value)) (lifted a (owners d)) ↔
      valid a (record d).rows := by
  apply projection a _ _ (spares (record d).value)
  intro k
  rw [Nat.zero_add]
  rfl

#print axioms emptyThree
#print axioms addThree
#print axioms concatThree
#print axioms outerThree
#print axioms circleThree
#print axioms cycleThree
#print axioms groupsThree
#print axioms compiledThree
#print axioms compiledWidth
#print axioms skipCopies
#print axioms literalTriple
#print axioms twoRows
#print axioms projection
#print axioms externalExact
end SatReview.Gen

