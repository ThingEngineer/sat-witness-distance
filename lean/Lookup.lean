import Ports
namespace SatReview.Gen

def encodesAt (a : Env) (p : Constants) (addr : Bus) (r t : Nat) :=
  ∀ j, j < r → readW a (addr.getD j p.zero) = digit t j
def wired (p : Constants) (addr : Bus) (r i : Nat) :=
  ∀ j, j < r → (addr.getD j p.zero).id < i

theorem moveAddress (p : Constants) (addr : Bus) (r i t : Nat) (a b : Env)
    (w : wired p addr r i) (e : preserve a b i) (h : encodesAt a p addr r t) :
    encodesAt b p addr r t := fun j hj =>
  (oldWire a b i e _ (w j hj)).trans (h j hj)

theorem lookupParts (p : Constants) (addr : Bus) (r i : Nat) (d : List Nat) (a : Env) :
    let s := selection r d i
    valid a (lookup p r addr d i).rows ↔ valid a s.rows ∧
      ∀ j, j < r → portEq a p addr s.value.fst s.value.snd s.next j := by
  let s := selection r d i
  let u := ports p addr s.value.fst s.value.snd r
  have q := joinValid a s.rows ((u s.next).rows ++ [])
  have t := joinValid a (u s.next).rows []
  have b := portsExact p addr s.value.fst s.value.snd a s.next r
  exact ⟨fun h => ⟨(q.mp h).left,b.mp (t.mp (q.mp h).right).left⟩,
    fun h => q.mpr ⟨h.left,t.mpr ⟨b.mpr h.right,True.intro⟩⟩⟩

theorem lookupExtend (p : Constants) (addr : Bus) (r i t : Nat) (d : List Nat)
    (pos : 0 < i) (w : wired p addr r i) (a : Env)
    (lt : t < 2^r) (h : encodesAt a p addr r t) :
    ∃ b, preserve a b i ∧ valid b (lookup p r addr d i).rows := by
  let s := selection r d i
  have q := selectionLaw r i d pos
  cases q.existsAt a t lt with
  | intro b hb =>
    let c := install b s.next (digit (d.getD t 0))
    have e : preserve b c s.next := fun j hj => if_pos hj
    have ac := keepBoth hb.left (keepTo e q.grows)
    have good := q.stable b c hb.right.left e
    have fl := leafNames r i
    have earlyLeaves : early (allocateLeaves r i).value s.next := by
      have st0 : i ≤ (allocateLeaves r i).next := by rw [fl.next]; exact Nat.le_add_right _ _
      have u := treeLaw true r _ _ (Nat.lt_of_lt_of_le pos st0) fl.before fl.len
      have x := allColumns r _ (fun j => j) (List.range r) _
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le pos st0) u.grows) (earlier _ fl.before u.grows) fl.len
      have y := allColumns r _ (fun j => d.getD j 0) (List.range r) _
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le pos st0) u.grows) x.grows)
        (earlier _ fl.before (Nat.le_trans u.grows x.grows)) fl.len
      exact earlier _ fl.before (Nat.le_trans u.grows (Nat.le_trans x.grows y.grows))
    have mark := hotStable _ _ _ b c (Nat.lt_of_lt_of_le pos q.grows) earlyLeaves hb.right.right e
    have out := q.output c t good mark
    refine ⟨c,ac,(lookupParts p addr r i d c).mpr ⟨good,?_⟩⟩
    intro j hj
    exact ⟨(moveAddress p addr r i t a c w ac h j hj).trans
        (rootsAt c _ r t j out.left hj).symm,
      (installed b s.next (digit (d.getD t 0)) j).trans
        (rootsAt c _ r _ j out.right hj).symm⟩

theorem lookupRead (p : Constants) (addr : Bus) (r i : Nat) (d : List Nat)
    (pos : 0 < i) (a : Env) (ok : valid a (lookup p r addr d i).rows) :
    ∃ t, t < 2^r ∧ hot a (allocateLeaves r i).value t ∧ encodesAt a p addr r t ∧
      ∀ j, j < r → a ((selection r d i).next+j) = digit (d.getD t 0) j := by
  have q := selectionLaw r i d pos
  have v := (lookupParts p addr r i d a).mp ok
  cases q.index a v.left with
  | intro t ht =>
    have out := q.output a t v.left ht
    have lt := ht.left
    rw [(leafNames r i).len] at lt
    exact ⟨t,lt,ht,fun j hj => (v.right j hj).left.trans (rootsAt _ _ _ _ _ out.left hj),
      fun j hj => (v.right j hj).right.trans (rootsAt _ _ _ _ _ out.right hj)⟩

theorem addressUnique (p : Constants) (addr : Bus) (r t u : Nat) (a : Env)
    (lt : t < 2^r) (lu : u < 2^r) (x : encodesAt a p addr r t) (y : encodesAt a p addr r u) :
    t = u := digitsInject t u r (fun j hj => (x j hj).symm.trans (y j hj))
      ((shiftSmall r t lt).trans (shiftSmall r u lu).symm)

theorem lookupUnique (p : Constants) (addr : Bus) (r i : Nat) (d : List Nat)
    (pos : 0 < i) (w : wired p addr r i) (a b : Env)
    (ha : valid a (lookup p r addr d i).rows) (hb : valid b (lookup p r addr d i).rows)
    (e : preserve a b i) : preserve a b (lookup p r addr d i).next := by
  let s := selection r d i
  have q := selectionLaw r i d pos
  cases lookupRead p addr r i d pos a ha with
  | intro t ht =>
    cases lookupRead p addr r i d pos b hb with
    | intro u hu =>
      have tu := addressUnique p addr r t u b ht.left hu.left
        (moveAddress p addr r i t a b w e ht.right.right.left) hu.right.right.left
      cases tu
      have same := q.unique a b t ((lookupParts _ _ _ _ _ _).mp ha).left
        ((lookupParts _ _ _ _ _ _).mp hb).left e ht.right.left hu.right.left
      have endAt : (lookup p r addr d i).next = s.next+r :=
        portsNext p addr s.value.fst s.value.snd s.next r
      rw [endAt]
      intro j hj
      cases Nat.lt_or_ge j s.next with
      | inl lt => exact same j lt
      | inr ge =>
        cases Nat.le.dest ge with
        | intro k hk =>
          rw [← hk] at hj
          have lt := Rank.cancelLt hj
          rw [← hk]
          exact (hu.right.right.right k lt).trans (ht.right.right.right k lt).symm

theorem lookupResult (p : Constants) (addr : Bus) (r i t : Nat) (d : List Nat)
    (pos : 0 < i) (a : Env) (lt : t < 2^r) (h : encodesAt a p addr r t)
    (ok : valid a (lookup p r addr d i).rows) :
    (lookup p r addr d i).value.length = r ∧
    encodesAt a p (lookup p r addr d i).value r (d.getD t 0) := by
  let s := selection r d i
  let portList := (ports p addr s.value.fst s.value.snd r s.next).value
  refine ⟨(revLength portList []).trans (portsLen _ _ _ _ _ _),?_⟩
  cases lookupRead p addr r i d pos a ok with
  | intro u hu =>
    have tu := addressUnique p addr r t u a lt hu.left h hu.right.right.left
    cases tu
    intro j hj
    have eq : (lookup p r addr d i).value.getD j p.zero = plain (s.next+j) :=
      portAt p addr s.value.fst s.value.snd s.next r j [] hj
    rw [eq,readPlain]
    exact hu.right.right.right j hj

#print axioms moveAddress
#print axioms lookupParts
#print axioms lookupExtend
#print axioms lookupRead
#print axioms addressUnique
#print axioms lookupUnique
#print axioms lookupResult
end SatReview.Gen

