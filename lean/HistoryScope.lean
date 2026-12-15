import Reserve
namespace SatReview.Gen.Names
variable {i : Nat} {g : Env} {p : Constants} {xs : Bus}

def allowance (r : Nat) := 4*(16+8*r)*(r+1+2*(r*r))

theorem lookupPass (b : Book g i) (hp : InScope (publicName g) i p)
    (hx : InScope (publicName g) i xs) (r : Nat) (d : List Nat) :
    Pass g i (lookup p r xs d) (allowance r) := by
  let s := selection r d i
  let u := reserve g i s.next
  let S := localName u i
  have sl := selectionRun (forestFree b.pos) r d
  have e : Ext g i u s.next := reserveExt b sl.grows
  have io : InScope S s.next s.value := View.move (reserved b) sl.out
  let pt := ports p xs s.value.fst s.value.snd r s.next
  have pl : Run S s.next (ports p xs s.value.fst s.value.snd r) :=
    portsRun (portsFree b sl.grows) (View.move (includePublic u i _) (e.carry hp))
      (View.move (includePublic u i _) (e.carry hx)) io.left io.right r
  let q := lookup p r xs d i
  have sh : InScope S s.next s.rows := View.move (reserved b) sl.rows
  have ph : InScope S pt.next (pt.rows ++ []) := app pl.rows (ys:=[]) True.intro
  have rows : InScope S q.next q.rows := app (raiseScope sh pl.grows) ph
  have out : InScope (publicName u) pt.next pt.value :=
    publicPorts pl.out (portsPlain p xs _ _ r _)
  refine ⟨u,e.thenExt (e.book.later pl.grows),rows,reversed out,?_⟩
  intro a ok
  have w : wired p xs r i := fun n _ => (inside hx n (d:=p.zero) hp.left).left
  have cap : flipBill a q.rows s.next ≤ flipBill a q.rows i + allowance r :=
    singleLookupBudget p xs r i d a b.pos w ok
  have eq : bill (throughFee a s.next) q.rows =
      bill (throughFee a i) q.rows + bill (treeFee a) q.rows :=
    splitBill rows (feeWindow b.pos sl.grows a)
  rw [throughBill,throughBill] at eq
  rw [eq] at cap
  exact plusCancel cap

theorem restorePass (b : Book g i) (hp : InScope (publicName g) i p)
    (hx : InScope (publicName g) i xs) (w r : Nat) (m : MapData) :
    Pass g i (restore p w r m xs) (allowance r) := by
  unfold restore
  apply beforePass b (divideRun b.free hp w m.kept.length hx)
  intro j ij qr hq
  have e := b.later ij
  apply chainPass (n:=0) (lookupPass e.book (e.carry hp) (xs:=qr.snd) hq.right r m.kept)
  intro u k f low hl
  have t := e.thenExt f
  exact plainPass f.book (tailRun f.book.free (t.carry hp) _ _ _ (t.carry hx)
    (app hl (taking (f.carry (x:=qr.fst) hq.left) _)))

theorem historyPass (b : Book g i) (hp : InScope (publicName g) i p)
    (hx : InScope (publicName g) i xs) (w r : Nat) (ms : List MapData) :
    Pass g i (history p w r ms xs) (deviation ms.length r) := by
  have go (n : Nat) : Pass g i
      (steps (fun j => restore p w r (ms.getD j ⟨0,[]⟩)) xs n) (allowance r*n) := by
    induction n with
    | zero => exact plainPass b (pureRun hx)
    | succ n ih =>
      rw [steps,Nat.mul_succ (allowance r)]
      apply chainPass ih
      intro u j e a ha
      exact restorePass e.book (e.carry hp) ha w r _
  have eq : allowance r * ms.length = deviation ms.length r := by
    unfold allowance deviation
    rw [Rank.reassoc 4,Rank.reassoc 4,Nat.mul_comm _ ms.length]
  rw [← eq]
  exact go ms.length
#print axioms lookupPass
#print axioms restorePass
#print axioms historyPass
end SatReview.Gen.Names
