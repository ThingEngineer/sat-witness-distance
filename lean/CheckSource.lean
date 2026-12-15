import HistoryDet
namespace SatReview.Gen.Hist
open Names
def asBit (v : Nat) : Env := digit v

def rowValue (p : Constants) (a : Env) (xs : Bus) (c : List (Nat × Bool)) :=
  let lits := c.map (fun l => flipIf (xs.getD l.fst p.zero) (!l.snd))
  let x := lits.getD 0 p.zero
  let y := lits.getD 1 x
  let z := lits.getD 2 y
  or2 (or2 (readW a x) (readW a y)) (readW a z)

theorem cellValue (a : Env) (i : Nat) (x y z acc : Wire)
    (ok : valid a (binary or2 x y i).rows ∧
      valid a (binary or2 (plain i) z (i+1)).rows ∧
      valid a (binary and2 acc (plain (i+1)) (i+2)).rows) :
    readW a (plain (i+2)) =
      (readW a acc && or2 (or2 (readW a x) (readW a y)) (readW a z)) := by
  have u := (binaryRule a _ _ _ _).mp ok.left
  have v := (binaryRule a _ _ _ _).mp ok.right.left
  have w := (binaryRule a _ _ _ _).mp ok.right.right
  rw [readPlain,u] at v
  rw [readPlain,v] at w
  rw [readPlain]
  exact w

theorem clauseValue (p : Constants) (a : Env) (xs : Bus) (c : List (Nat × Bool))
    (acc : Wire) (i : Nat) (ok : valid a (clauseStep p xs c acc i).rows) :
    readW a (clauseStep p xs c acc i).value = (readW a acc && rowValue p a xs c) := by
  let lits := c.map (fun l => flipIf (xs.getD l.fst p.zero) (!l.snd))
  let x := lits.getD 0 p.zero
  let y := lits.getD 1 x
  let z := lits.getD 2 y
  let f := binary or2 x y i
  let g := binary or2 (plain i) z (i+1)
  let h := binary and2 acc (plain (i+1)) (i+2)
  have s := (joinValid a f.rows (g.rows ++ h.rows)).mp ok
  exact cellValue a i x y z acc ⟨s.left,(joinValid a g.rows h.rows).mp s.right⟩

variable {n : Nat} {p : Constants} {a : Env} {xs : Bus}

def litWire (p : Constants) (xs : Bus) (l : Lit n) :=
  flipIf (xs.getD l.idx.val p.zero) (!l.sign)

theorem litValue (p : Constants) (a : Env) (l : Lit n) (len : n ≤ xs.length) :
    readW a (litWire p xs l) = (digit (unsigned a xs) l.idx.val == l.sign) := by
  unfold litWire
  rw [readFlip,digitsAt a p xs _ (Nat.lt_of_lt_of_le l.idx.isLt len)]
  cases digit (unsigned a xs) l.idx.val <;> cases l.sign <;> rfl

def eraseClause (c : Clause n) := c.map (fun l => (l.idx.val,l.sign))

theorem padded (u v z : Bool) :
    or2 (or2 u u) u = (u || false) ∧
    or2 (or2 u v) v = (u || (v || false)) ∧
    or2 (or2 u v) z = (u || (v || (z || false))) := by
  cases u <;> cases v <;> cases z <;> exact ⟨rfl,rfl,rfl⟩

theorem sourceRow (c : Clause n) (width : c.length ≤ 3)
    (len : n ≤ xs.length) (zero : readW a p.zero = false) :
    rowValue p a xs (eraseClause c) = clauseEval (asBit (unsigned a xs)) c := by
  let val := fun l : Lit n => readW a (litWire p xs l)
  have eq (l : Lit n) : (asBit (unsigned a xs) l.idx.val == l.sign) = val l :=
    (litValue p a l len).symm
  cases c with
  | nil =>
    have e : rowValue p a xs (eraseClause ([] : Clause n)) =
        or2 (or2 (readW a p.zero) (readW a p.zero)) (readW a p.zero) := rfl
    rw [e,zero]; rfl
  | cons u us =>
    cases us with
    | nil =>
      rw [clauseEval,clauseEval,eq]
      exact (padded (val u) false false).left
    | cons v vs =>
      cases vs with
      | nil =>
        rw [clauseEval,clauseEval,clauseEval,eq,eq]
        exact (padded (val u) (val v) false).right.left
      | cons z zs =>
        cases zs with
        | nil =>
          rw [clauseEval,clauseEval,clauseEval,clauseEval,eq,eq,eq]
          exact (padded (val u) (val v) (val z)).right.right
        | cons y ys =>
          exact False.elim (Nat.not_lt_zero _ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ width))))

def tested (p : Constants) (a : Env) (xs : Bus) (src : Source) : Nat → Bool
  | 0 => true
  | j+1 => tested p a xs src j && rowValue p a xs (src.getD j [])

theorem testedStep (p : Constants) (a : Env) (xs : Bus) (c : List (Nat × Bool))
    (cs : Source) (k : Nat) :
    tested p a xs (c :: cs) (k+1) = (rowValue p a xs c && tested p a xs cs k) := by
  induction k with
  | zero =>
    have e : (c :: cs).getD 0 [] = c := rfl
    rw [tested,tested,tested,e]
    cases rowValue p a xs c <;> rfl
  | succ k ih =>
    rw [tested,ih,tested]
    have e : (c :: cs).getD (k+1) [] = cs.getD k [] := rfl
    rw [e]
    cases rowValue p a xs c <;> cases tested p a xs cs k <;> rfl

theorem testedSource (g : CNF n) (width : Width g) (len : n ≤ xs.length)
    (z : readW a p.zero = false) :
    tested p a xs (unpack g) (unpack g).length = eval (asBit (unsigned a xs)) g := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    have e : unpack (c :: cs) = eraseClause c :: unpack cs := rfl
    rw [e,List.length_cons,testedStep,sourceRow c (width c (List.Mem.head _)) len z,
      ih (fun l hl => width l (List.Mem.tail _ hl)),eval]

theorem checkValue (g : CNF n) (width : Width g) (len : n ≤ xs.length)
    (pins : Pins p a) (i : Nat) (ok : valid a (checkSource p xs (unpack g) i).rows) :
    readW a (checkSource p xs (unpack g) i).value = eval (asBit (unsigned a xs)) g := by
  let src := unpack g
  let check := fun j => clauseStep p xs (src.getD j [])
  have go (j : Nat) (h : valid a (steps check p.one j i).rows) :
      readW a (steps check p.one j i).value = tested p a xs src j := by
    induction j with
    | zero => exact pins.right
    | succ j ih =>
      let q := steps check p.one j i
      have parts := (validSeq a (steps check p.one j) (check j) i).mp h
      have t := clauseValue p a xs (src.getD j []) q.value q.next parts.right
      have eq : readW a q.value = tested p a xs src j := ih parts.left
      rw [eq] at t
      exact t
  exact (go src.length ok).trans (testedSource g width len pins.left)
#print axioms cellValue
#print axioms clauseValue
#print axioms litValue
#print axioms padded
#print axioms sourceRow
#print axioms testedStep
#print axioms testedSource
#print axioms checkValue
end SatReview.Gen.Hist
