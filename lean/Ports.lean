import Selection
namespace SatReview.Gen

theorem xnorRule (a : Env) (x : Wire) (z : Aux) (i : Nat) :
    valid a (link x z i).rows ↔ readW a x = active a z := by
  apply Iff.trans (linkTruth a x z i)
  unfold active
  cases av a root <;> cases av a z <;> cases readW a x <;> decide

theorem dataRule (a : Env) (z : Aux) (i : Nat) :
    valid a (dataBit z i).rows ↔ a i = active a z := by
  have p := validSeq a label (fun x => seqB (link x z) (fun _ => done x)) i
  have q := validSeq a (link (plain i) z) (fun _ => done (plain i)) (i+1)
  have t := xnorRule a (plain i) z (i+1)
  rw [readPlain] at t
  exact ⟨fun h => t.mp (q.mp (p.mp h).right).left,fun h =>
    p.mpr ⟨labelRule a i,q.mpr ⟨t.mpr h,True.intro⟩⟩⟩

def port (p : Constants) (addr : Bus) (u v : Signals) (j : Nat) (xs : Bus) : Build Bus 20 :=
  seqB (link (addr.getD j p.zero) (u.getD j root)) fun _ =>
  seqB (dataBit (v.getD j root)) fun b => done (b :: xs)

def ports (p : Constants) (addr : Bus) (u v : Signals) (r : Nat) :=
  steps (port p addr u v) [] r

def portEq (a : Env) (p : Constants) (addr : Bus) (u v : Signals) (i j : Nat) :=
  readW a (addr.getD j p.zero) = active a (u.getD j root) ∧ a (i+j) = active a (v.getD j root)

theorem portLaw (p : Constants) (addr : Bus) (u v : Signals) (a : Env) (i j : Nat) (xs : Bus) :
    valid a (port p addr u v j xs (i+j)).rows ↔ portEq a p addr u v i j := by
  let q := link (addr.getD j p.zero) (u.getD j root)
  let t := dataBit (v.getD j root)
  have h := validSeq a q (fun _ => seqB t (fun b => done (b :: xs))) (i+j)
  have g := validSeq a t (fun b => done (b :: xs)) (i+j)
  have x := xnorRule a (addr.getD j p.zero) (u.getD j root) (i+j)
  have y := dataRule a (v.getD j root) (i+j)
  exact ⟨fun e => ⟨x.mp (h.mp e).left,y.mp (g.mp (h.mp e).right).left⟩,
    fun e => h.mpr ⟨x.mpr e.left,g.mpr ⟨y.mpr e.right,True.intro⟩⟩⟩

theorem portsNext (p : Constants) (addr : Bus) (u v : Signals) (i r : Nat) :
    (ports p addr u v r i).next = i+r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg Nat.succ ih

theorem portsExact (p : Constants) (addr : Bus) (u v : Signals) (a : Env) (i r : Nat) :
    valid a (ports p addr u v r i).rows ↔ ∀ j, j < r → portEq a p addr u v i j := by
  induction r with
  | zero => exact ⟨fun _ j hj => False.elim (Nat.not_lt_zero j hj),fun _ => True.intro⟩
  | succ r ih =>
    apply Iff.trans (validSeq a (ports p addr u v r) (port p addr u v r) i)
    rw [portsNext]
    have t := portLaw p addr u v a i r (ports p addr u v r i).value
    constructor
    · intro h j hj
      cases Nat.lt_or_ge j r with
      | inl lt => exact ih.mp h.left j lt
      | inr ge =>
        have eq := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
        cases eq
        exact t.mp h.right
    · intro h
      exact ⟨ih.mpr (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self r))),
        t.mpr (h r (Nat.lt_succ_self _))⟩

theorem portsLen (p : Constants) (addr : Bus) (u v : Signals) (i r : Nat) :
    (ports p addr u v r i).value.length = r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg Nat.succ ih

theorem portAt (p : Constants) (addr : Bus) (u v : Signals) (i r j : Nat) (tail : Bus)
    (hj : j < r) :
    (List.reverseAux (ports p addr u v r i).value tail).getD j p.zero = plain (i+j) := by
  induction r generalizing tail with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ r ih =>
    let pre := ports p addr u v r i
    have e : List.reverseAux (ports p addr u v (r+1) i).value tail =
        List.reverseAux pre.value (plain pre.next :: tail) := rfl
    rw [e]
    cases Nat.lt_or_ge j r with
    | inl lt => exact ih _ lt
    | inr ge =>
      have jr := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
      cases jr
      have g := getHigh p pre.value (plain pre.next :: tail) 0
      have l : pre.value.length = j := portsLen _ _ _ _ _ _
      have en : pre.next = i+j := portsNext _ _ _ _ _ _
      rw [l,Nat.add_zero] at g
      exact g.trans (congrArg plain en)

theorem rootsAt (a : Env) (xs : Signals) (r t j : Nat)
    (h : rootsRead a xs = wordOf r t) (hj : j < r) :
    active a (xs.getD j root) = digit t j := by
  have go (ys : Signals) (k : Nat) :
      active a (ys.getD k root) = (rootsRead a ys).getD k (active a root) := by
    induction ys generalizing k with
    | nil => cases k <;> rfl
    | cons y ys ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k
  rw [go,h]
  exact rangeGet _ _ _ [] j hj

theorem digitsInject (x y r : Nat) (low : ∀ j, j < r → digit x j = digit y j)
    (high : x >>> r = y >>> r) : x = y := by
  induction r generalizing x y with
  | zero => exact high
  | succ r ih =>
    rw [shiftSplit,shiftSplit] at high
    have h : x/2 = y/2 := by
      apply ih _ _ _ high
      intro j hj
      have q := low (j+1) (Nat.succ_lt_succ hj)
      unfold digit at q
      rw [shiftSplit,shiftSplit] at q
      exact q
    have d (n : Nat) : bit (digit n 0) = n%2 := by
      have z := Nat.mod_lt n (Nat.zero_lt_succ 1)
      have e : digit n 0 = (n%2 == 1) := rfl
      rw [e]
      cases f : n%2 with
      | zero => rfl
      | succ j =>
        rw [f] at z
        have u : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ z))
        rw [u]
        rfl
    have e := qrDecomp x 2
    rw [← d x,low 0 (Nat.zero_lt_succ _),d y,h,qrDecomp] at e
    exact e.symm

#print axioms xnorRule
#print axioms dataRule
#print axioms portLaw
#print axioms portsNext
#print axioms portsExact
#print axioms portsLen
#print axioms portAt
#print axioms rootsAt
#print axioms digitsInject
end SatReview.Gen

