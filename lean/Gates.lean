import FiniteSAT

/- Draft 3, §§4–5. Actual clause records, prior to splitting.
   Each position is charged twice. No distinctness assumption on inputs. -/
namespace SatReview.Emit
variable {n : Nat}

def val (a : Nat → Bool) (x : Lit n) := a x.idx.val == x.sign
def exclude (x : Lit n) (b : Bool) : Lit n := ⟨x.idx, xor2 x.sign b⟩
def row (f : Bool → Bool → Bool) (x y z : Lit n) (i j : Bool) : Clause n :=
  [exclude x i, exclude y j, exclude z (!(f i j))]
def gate (f : Bool → Bool → Bool) (x y z : Lit n) : CNF n :=
  [row f x y z false false, row f x y z false true,
   row f x y z true false, row f x y z true true]
def pin (x anchor : Lit n) : CNF n :=
  [[x,x,anchor],[x,x,exclude anchor true]]
def incident (x anchor : Lit n) : CNF n :=
  [[x,exclude x true,anchor]]
def cyclePair (x y z : Lit n) : CNF n :=
  [[exclude x true,y,z],[exclude x true,y,exclude z true]]

theorem excludeVal (a : Nat → Bool) (x : Lit n) (b : Bool) :
    val a (exclude x b) = xor2 (val a x) b := by
  unfold val exclude
  cases a x.idx.val <;> cases x.sign <;> cases b <;> rfl

theorem rowEval (a : Nat → Bool) (f : Bool → Bool → Bool) (x y z : Lit n) (i j : Bool) :
    clauseEval a (row f x y z i j) =
      (xor2 (val a x) i || (xor2 (val a y) j || (xor2 (val a z) (!(f i j)) || false))) := by
  rw [← excludeVal, ← excludeVal, ← excludeVal]
  rfl

theorem gateEval (a : Nat → Bool) (f : Bool → Bool → Bool) (x y z : Lit n) :
    eval a (gate f x y z) = (val a z == f (val a x) (val a y)) := by
  unfold gate
  rw [eval,eval,eval,eval,eval,rowEval,rowEval,rowEval,rowEval]
  cases val a x <;> cases val a y <;> cases val a z <;>
    cases f false false <;> cases f false true <;> cases f true false <;> cases f true true <;> rfl

theorem gateIff (a : Nat → Bool) (f : Bool → Bool → Bool) (x y z : Lit n) :
    Accept (gate f x y z) a ↔ val a z = f (val a x) (val a y) := by
  unfold Accept
  rw [gateEval]
  cases val a z <;> cases f (val a x) (val a y) <;> decide

theorem tripleEval (a : Nat → Bool) (x y z : Lit n) :
    clauseEval a [x,y,z] = (val a x || (val a y || (val a z || false))) := rfl

theorem pinEval (a : Nat → Bool) (x anchor : Lit n) :
    eval a (pin x anchor) = val a x := by
  unfold pin
  rw [eval,eval,eval,tripleEval,tripleEval,excludeVal]
  cases val a x <;> cases val a anchor <;> rfl

theorem incidentEval (a : Nat → Bool) (x anchor : Lit n) :
    eval a (incident x anchor) = true := by
  unfold incident
  rw [eval,eval,tripleEval,excludeVal]
  cases val a x <;> cases val a anchor <;> rfl

theorem cycleEval (a : Nat → Bool) (x y z : Lit n) :
    eval a (cyclePair x y z) = (!val a x || val a y) := by
  unfold cyclePair
  rw [eval,eval,eval,tripleEval,tripleEval,excludeVal,excludeVal]
  cases val a x <;> cases val a y <;> cases val a z <;> rfl

-- A mask selects which logical labels count as ordinary.
abbrev Mask (n : Nat) := Fin n → Bool
def copies (m : Mask n) : Clause n → Nat
  | [] => 0
  | l :: ls => 2 * bit (m l.idx) + copies m ls

def charge (m : Mask n) : CNF n → Nat
  | [] => 0
  | c :: cs => copies m c + charge m cs

theorem appendCharge (m : Mask n) (g h : CNF n) :
    charge m (g ++ h) = charge m g + charge m h := by
  induction g with
  | nil => rw [charge, Nat.zero_add]; rfl
  | cons c cs ih =>
    rw [List.cons_append,charge,charge,ih,Nat.add_assoc]

theorem gateCharge (m : Mask n) (f : Bool → Bool → Bool) (x y z : Lit n) :
    charge m (gate f x y z) =
      8 * (bit (m x.idx) + bit (m y.idx) + bit (m z.idx)) := by
  unfold gate row exclude
  repeat rw [charge]
  repeat rw [copies]
  cases m x.idx <;> cases m y.idx <;> cases m z.idx <;> rfl

theorem ordinaryGate (m : Mask n) (f : Bool → Bool → Bool) (x y z : Lit n) :
    charge m (gate f x y z) ≤ 24 := by
  rw [gateCharge]
  cases m x.idx <;> cases m y.idx <;> cases m z.idx <;> decide

theorem interfaceGate (m : Mask n) (f : Bool → Bool → Bool) (x y z : Lit n)
    (hx : m x.idx = true) (hy : m y.idx = false) (hz : m z.idx = false) :
    charge m (gate f x y z) = 8 := by
  rw [gateCharge,hx,hy,hz]
  rfl

theorem pinCharge (m : Mask n) (x r : Lit n)
    (hx : m x.idx = true) (hr : m r.idx = false) :
    charge m (pin x r) = 8 := by
  unfold pin exclude
  repeat rw [charge]
  repeat rw [copies]
  rw [hx,hr]
  rfl

theorem incidentCharge (m : Mask n) (x r : Lit n)
    (hx : m x.idx = true) (hr : m r.idx = false) :
    charge m (incident x r) = 4 := by
  unfold incident exclude
  repeat rw [charge]
  repeat rw [copies]
  rw [hx,hr]
  rfl

#print axioms excludeVal
#print axioms rowEval
#print axioms gateEval
#print axioms gateIff
#print axioms tripleEval
#print axioms pinEval
#print axioms incidentEval
#print axioms cycleEval
#print axioms appendCharge
#print axioms gateCharge
#print axioms ordinaryGate
#print axioms interfaceGate
#print axioms pinCharge
#print axioms incidentCharge
end SatReview.Emit
