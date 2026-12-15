import TreeBase
namespace SatReview.Gen
variable {sel : Bool} {i j k : Nat} {xs ys zs : Signals} {rs ts : Rows}

theorem wireLayer (s : Bool) (h : early xs i) : Layer s i xs i xs [] :=
  ⟨Nat.le_refl _,h,fun _ _ _ _ => True.intro,fun _ _ _ _ p => p,
    fun _ _ _ => rfl,fun a _ => ⟨a,fun _ _ => rfl,True.intro⟩⟩

theorem pairLayer (s : Bool) (x y : Aux) (pos : 0 < i) (hx : x.id < i) (hy : y.id < i) :
    Layer s i [x,y] (i+1) [aux i] (couple s x y i).rows := by
  have small : early [x,y] i := by
    intro u h
    cases h with
    | head => exact hx
    | tail _ p =>
      cases p with
      | head => exact hy
      | tail _ e => cases e
  have same (a b : Env) (h : preserve a b i) :
      maj (av b x) (av b y) (av b root) = maj (av a x) (av a y) (av a root) := by
    rw [sameAux a b i x h hx,sameAux a b i y h hy,sameAux a b i root h pos]
  refine ⟨Nat.le_add_right _ _,?_,?_,?_,?_,?_⟩
  · intro u h
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ p => cases p
  · intro a b ha h
    have p := (coupleLaw a x y s i).mp ha
    have e := keepTo h (Nat.le_add_right i 1)
    apply (coupleLaw b x y s i).mpr
    rw [same a b e,sameMass a b i _ pos small e,h i (Nat.lt_succ_self _)]
    exact p
  · intro a b ha hb e
    apply keepNext e
    exact ((coupleLaw b x y s i).mp hb).left.trans ((same a b e).trans
      ((coupleLaw a x y s i).mp ha).left.symm)
  · intro a ha h
    have t := (coupleLaw a x y s i).mp ha
    have l : mass a [x,y] ≤ 1 := Or.elim h t.right (fun z => z)
    rw [mass,mass,Nat.add_zero]
    unfold active
    rw [auxRead,t.left]
    exact relativeOr _ _ _ l
  · intro a h
    let val := maj (av a x) (av a y) (av a root)
    let b := install a i (fun _ => val)
    have hp : preserve a b i := fun j hj => if_pos hj
    refine ⟨b,hp,(coupleLaw b x y s i).mpr ?_⟩
    rw [same a b hp,sameMass a b i _ pos small hp]
    exact ⟨installed a i (fun _ => val) 0,fun _ => h⟩

theorem serial (pos : 0 < i) (start : early xs i) (p : Layer sel i xs j ys rs) (q : Layer sel j ys k zs ts) :
    Layer sel i xs k zs (rs ++ ts) := by
  refine ⟨Nat.le_trans p.grows q.grows,q.ends,?_,?_,?_,?_⟩
  · intro a b ha e
    have h := (joinValid a rs ts).mp ha
    exact (joinValid b rs ts).mpr
      ⟨p.stable a b h.left (keepTo e q.grows),q.stable a b h.right e⟩
  · intro a b ha hb e
    have u := (joinValid a rs ts).mp ha
    have v := (joinValid b rs ts).mp hb
    exact q.unique a b u.right v.right (p.unique a b u.left v.left e)
  · intro a ha h
    have t := (joinValid a rs ts).mp ha
    have eq := p.balance a t.left h
    apply Eq.trans _ eq
    apply q.balance a t.right
    rw [eq]
    exact h
  · intro a h
    cases p.extend a h with
    | intro b hb =>
      have le := p.balance b hb.right
      have low : mass b xs ≤ 1 := by
        rw [sameMass a b i _ pos start hb.left]
        exact h
      have low' : mass b ys ≤ 1 := by rw [le (Or.inr low)]; exact low
      cases q.extend b low' with
      | intro c hc =>
        exact ⟨c,keepBoth hb.left (keepTo hc.left p.grows),
          (joinValid c rs ts).mpr ⟨p.stable b c hb.right hc.left,hc.right⟩⟩

theorem parallel (x y z : Aux) (pos : 0 < i) (earlyTail : early xs i)
    (p : Layer sel i [x,y] j [z] rs) (q : Layer sel j xs k ys ts) :
    Layer sel i (x :: y :: xs) k (z :: ys) (rs ++ (ts ++ [])) := by
  have pack (a : Env) : valid a (rs ++ (ts ++ [])) ↔ valid a rs ∧ valid a ts := by
    have u := joinValid a rs (ts ++ [])
    have v := joinValid a ts []
    exact ⟨fun h => ⟨(u.mp h).left,(v.mp (u.mp h).right).left⟩,
      fun h => u.mpr ⟨h.left,v.mpr ⟨h.right,True.intro⟩⟩⟩
  have add (a : Env) : mass a (x :: y :: xs) = mass a [x,y] + mass a xs := by
    rw [mass,mass,twoMass,Nat.add_assoc]
  refine ⟨Nat.le_trans p.grows q.grows,?_,?_,?_,?_,?_⟩
  · intro u hu
    cases hu with
    | head => exact Nat.lt_of_lt_of_le (p.ends z (List.Mem.head _)) q.grows
    | tail _ t => exact q.ends u t
  · intro a b ha e
    have h := (pack a).mp ha
    exact (pack b).mpr ⟨p.stable a b h.left (keepTo e q.grows),q.stable a b h.right e⟩
  · intro a b ha hb e
    have u := (pack a).mp ha
    have v := (pack b).mp hb
    exact q.unique a b u.right v.right (p.unique a b u.left v.left e)
  · intro a ha h
    have t := (pack a).mp ha
    rw [add] at h
    have e := p.balance a t.left (Or.elim h Or.inl (fun l => Or.inr (Nat.le_trans (Nat.le_add_right _ _) l)))
    have f := q.balance a t.right (Or.elim h Or.inl (fun l => Or.inr (Nat.le_trans (Nat.le_add_left _ _) l)))
    rw [add,mass,f,← e]
    rfl
  · intro a h
    rw [add] at h
    cases p.extend a (Nat.le_trans (Nat.le_add_right _ _) h) with
    | intro b hb =>
      have l : mass b xs ≤ 1 := by
        rw [sameMass a b i xs pos earlyTail hb.left]
        exact Nat.le_trans (Nat.le_add_left _ _) h
      cases q.extend b l with
      | intro c hc => exact ⟨c,keepBoth hb.left (keepTo hc.left p.grows),
          (pack c).mpr ⟨p.stable b c hb.right hc.left,hc.right⟩⟩

#print axioms wireLayer
#print axioms pairLayer
#print axioms serial
#print axioms parallel
end SatReview.Gen

