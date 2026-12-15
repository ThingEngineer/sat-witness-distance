import TrueTriples
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}

theorem consecutive {i : Nat} {h : i < n} {t : i+1 < n} {r : i+2 < n}
    {a b c : Bool} {g : CNF n} (f : trueTriples g) :
    trueTriples ([⟨⟨i,h⟩,a⟩,⟨⟨i+1,t⟩,b⟩,⟨⟨i+2,r⟩,c⟩]::g) := by
  apply trueCons
  · exact fun e => Nat.ne_of_lt (Nat.lt_succ_self i) (congrArg Fin.val e)
  · exact fun e => Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_succ_self _)) (congrArg Fin.val e)
  · exact fun e => Nat.ne_of_lt (Nat.lt_succ_self (i+1)) (congrArg Fin.val e)
  exact f

theorem freshExternal (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n) :
    trueTriples (external n rs j h) := by
  induction rs generalizing j with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    rw [external]
    apply consecutive
    apply consecutive
    exact ih _ _

theorem bucketTriples (q : Input) (j : Nat) :
    trueTriples (internal (bucket (groupArray (owners q)) j)) := by
  cases e : bucket (groupArray (owners q)) j with
  | nil => intro c hc; cases hc
  | cons i xs =>
    have hi : i ∈ bucket (groupArray (owners q)) j := by rw [e]; exact List.Mem.head _
    have h := fourEach q i
    rw [(bucketExact _ _ _).mp hi] at h
    rw [← e]
    exact cycleActual _ (simpleBucket _ _) h

theorem gatheredTriples (a : Bins n) (f : ∀ j, trueTriples (internal (bucket a j)))
    (k : Nat) (hk : k ≤ a.size) (xs : List (Group n)) (t : trueTriples (xs.map internal).join) :
    trueTriples ((collect a k hk xs).map internal).join := by
  induction k generalizing xs with
  | zero => exact t
  | succ k ih =>
    apply ih (Nat.le_of_succ_le hk) (a.get ⟨k,hk⟩ :: xs)
    rw [List.map,List.join]
    apply trueAppend _ t
    have e : bucket a k = a.get ⟨k,hk⟩ := getAt a.data k hk []
    rw [← e]
    exact f k

theorem internalTriples (q : Input) : trueTriples (allCycles (owners q)) := by
  have t := gatheredTriples _ (bucketTriples q) _ (Nat.le_refl _) [] (by intro c hc; cases hc)
  rw [← collectList] at t
  exact t

theorem physicalTriples (q : Input) : trueTriples (formula q) :=
  trueAppend (freshExternal _ _ _) (internalTriples q)

theorem deletionConnected (q : Input) (d : Option (Fin (owners q).length)) :
    Connected (formula q) d := actualIncidence q (physicalTriples q) d
#print axioms consecutive
#print axioms freshExternal
#print axioms bucketTriples
#print axioms gatheredTriples
#print axioms internalTriples
#print axioms physicalTriples
#print axioms deletionConnected
end SatReview.Gen.Hist
