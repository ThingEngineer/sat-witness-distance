import HistoryScope
namespace SatReview.Gen.Names
-- Stop immediately before scoring, returning the original rank bus.
def front (d : Input) :=
  seqB (allocate d.extra) fun inputs =>
  let p := inputs.fst
  let rank := inputs.snd
  let x := rank ++ [p.zero,p.zero]
  seqB (force (neg p.zero)) fun _ =>
  seqB (force p.one) fun _ =>
  seqB (plus p d.w x (number p d.w d.limit) true) fun comparison =>
  seqB (force (neg comparison.snd)) fun _ =>
  seqB (history p d.w d.r d.maps x) fun word =>
  seqB (checkSource p word d.source) fun ok =>
  seqB (force ok) fun _ => done rank

def cutoff (d : Input) := (front d 1).next
def back (d : Input) := scoring (front d 1).value d.r d.axes (cutoff d)
def initial : Env := fun n => match n with | 0 => false | _+1 => true

theorem initialBook : Book initial 1 := by
  refine ⟨rfl,Nat.zero_lt_succ _,?_⟩
  intro n hn
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ _ => rfl

theorem frontPass (d : Input) : Pass initial 1 (front d) (deviation d.maps.length d.r) := by
  unfold front
  have b := initialBook
  apply beforePass b (allocateRun b.free d.extra)
  intro j ij inputs hin
  let p := inputs.fst
  let rank := inputs.snd
  let x := rank ++ [p.zero,p.zero]
  have hp : InScope (publicName initial) j p := hin.left
  have hr : InScope (publicName initial) j rank := hin.right
  have hx : InScope (publicName initial) j x :=
    app hr (ys:=[p.zero,p.zero]) ⟨hp.left,hp.left,True.intro⟩
  have bj := (b.later ij).book
  apply beforePass bj (forceRun bj.free.anchor (x:=neg p.zero) hp.left)
  intro k jk _ _
  have bk := (bj.later jk).book
  apply beforePass bk (forceRun bk.free.anchor (raiseScope (x:=p.one) hp.right jk))
  intro l kl _ _
  have bl := (bk.later kl).book
  have jl := Nat.le_trans jk kl
  apply beforePass bl (plusRun bl.free (raiseScope hp jl) d.w (raiseScope hx jl)
    (numberScope (raiseScope hp jl) d.w d.limit) true)
  intro m lm cmp hc
  have bm := (bl.later lm).book
  apply beforePass bm (forceRun bm.free.anchor (x:=neg cmp.snd) hc.right)
  intro n mn _ _
  have bn := (bm.later mn).book
  have jn := Nat.le_trans jl (Nat.le_trans lm mn)
  apply chainPass (n:=0) (historyPass bn (raiseScope hp jn) (raiseScope hx jn) d.w d.r d.maps)
  intro u q e word hw
  apply plainPass e.book
  apply bindRun (checkRun e.book.free (e.carry (raiseScope hp jn)) hw d.source)
  intro r qr ok ho
  apply bindRun (forceRun (e.book.free.up qr).anchor ho)
  intro t rt _ _
  exact pureRun (raiseScope (e.carry (raiseScope hr jn)) (Nat.le_trans qr rt))

theorem push (xs ys zs : Rows) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun t => x :: t) ih

theorem recordSplit (d : Input) :
    (record d).rows = (front d 1).rows ++ (back d).rows ∧
    (record d).next = (back d).next ∧ (record d).value = (back d).value := by
  refine ⟨?_,rfl,rfl⟩
  have e (a b c f g h j k z : Rows) :
      a ++ (b ++ (c ++ (f ++ (g ++ (h ++ (j ++ (k ++ z))))))) =
      (a ++ (b ++ (c ++ (f ++ (g ++ (h ++ (j ++ (k ++ [])))))))) ++ z := by
    repeat rw [push]
    rfl
  let u := allocate d.extra 1
  let p := u.value.fst
  let xs := u.value.snd ++ [p.zero,p.zero]
  let t := plus p d.w xs (number p d.w d.limit) true u.next
  let w := history p d.w d.r d.maps xs t.next
  let s := checkSource p w.value d.source w.next
  exact e u.rows (force (neg p.zero) u.next).rows (force p.one u.next).rows t.rows
    (force (neg t.value.snd) t.next).rows w.rows s.rows (force s.value s.next).rows (back d).rows
#print axioms initialBook
#print axioms frontPass
#print axioms push
#print axioms recordSplit
end SatReview.Gen.Names
