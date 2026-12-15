import Weight
namespace SatReview.Gen.Hist
open Names
variable {n : Nat}
def byKey (j : Nat) (x : Wire) := hit j (key x)

theorem groupLength (j : Nat) (a : Bins n) (xs : Bus) (ys : Group n)
    (len : xs.length = ys.length) (cap : ∀ e, e ∈ xs.zip ys → key e.fst < a.size) :
    (bucket ((xs.zip ys).foldl place a) j).length = weigh (byKey j) xs + (bucket a j).length := by
  induction xs generalizing ys a with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases ys with
    | nil => cases len
    | cons y ys =>
      have ok : key x < a.size := cap (x,y) (List.Mem.head _)
      have sz : (place a (x,y)).size = a.size := by
        unfold Array.size
        rw [placeSet a (x,y) ok,setLength]
      have t := ih (place a (x,y)) ys (Nat.succ.inj len)
        (fun f hf => by rw [sz]; exact cap f (List.Mem.tail _ hf))
      refine t.trans ?_
      have e : (bucket (place a (x,y)) j).length = byKey j x + (bucket a j).length := by
        unfold bucket byKey
        rw [placeSet a (x,y) ok,getSet _ _ _ _ _ ok]
        cases decEq (key x) j with
        | isTrue eq =>
          rw [if_pos (show key (x,y).fst = j from eq),eq,yesHit,List.length_cons,Nat.add_comm 1]
          rfl
        | isFalse ne =>
          rw [if_neg (show key (x,y).fst ≠ j from ne),noHit _ _ ne,Nat.zero_add]
      rw [e,weigh,← Nat.add_assoc,Nat.add_comm (weigh _ xs)]

theorem keyedLength (xs : Bus) (j : Nat) :
    (bucket (groupArray xs) j).length = weigh (byKey j) xs := by
  have cap : ∀ e, e ∈ entries xs → key e.fst < (initBins xs).size := by
    intro e he
    rw [initLength,← (entryLaw xs e).mp he]
    exact (enoughRoom xs 0).right _ e.snd.isLt
  have h := groupLength j (initBins xs) xs (ids xs.length)
    (indicesLength _ (Nat.le_refl _) []).symm cap
  rw [initEmpty] at h
  exact h

theorem terminalGroup (d : Input) (k : Nat) (h : terminal d k) :
    (bucket (groupArray (owners d)) (2*k)).length = 13 := by
  rw [keyedLength,← indexed]
  refine Eq.trans ?_ (thirteen d k h)
  unfold copies
  rw [← indexed]
  apply sumCongr
  intro i hi
  let x := (owners d).getD i R
  have a : byKey (2*k) x = byId k x := by
    unfold byKey byId
    cases decEq x.id k with
    | isTrue e =>
      have t : x.plain = false := terminalTag d k h i hi e
      unfold key
      rw [e,t,yesHit]
      exact yesHit _
    | isFalse no =>
      have ne : key x ≠ 2*k := fun e => no (keyId x (liftA (aux k)) e)
      rw [noHit _ _ ne,noHit _ _ no]
  exact a

#print axioms groupLength
#print axioms keyedLength
#print axioms terminalGroup
end SatReview.Gen.Hist
