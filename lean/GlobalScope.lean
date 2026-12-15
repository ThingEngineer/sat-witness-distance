import Front
namespace SatReview.Gen.Names
-- The suffix is allowed to refer to public inputs, the anchor and
-- fresh auxiliaries. No positive auxiliary below the cut is accessible.
def close (g : Env) (i : Nat) : Env := fun k => if k < i then g k else false

variable {g : Env} {i j : Nat}

theorem scoreFreeNames (b : Book g i) : Free (localName (close g i) i) false i :=
  ⟨⟨b.pos,(if_pos b.pos).trans b.zero,Or.inl rfl⟩,
    fun _ e => ⟨if_neg (fun l => Nat.not_le_of_gt l e),Or.inr (Or.inr e)⟩⟩

theorem closeEarlier (g : Env) (i : Nat) :
    Sub (Under (publicName g) i) (Under (localName (close g i) i) i) :=
  fun _ _ a => ⟨a.left,(if_pos a.left).trans a.right.left,
    a.right.right.elim Or.inl (fun e => Or.inr (Or.inl e))⟩

theorem closedFront (g : Env) (e : i ≤ j) :
    Sub (Under (localName g 1) i) (Under (tagged (close g i)) j) :=
  fun _ _ a => ⟨Nat.lt_of_lt_of_le a.left e,(if_pos a.left).trans a.right.left⟩

theorem closedBack (g : Env) (i j : Nat) :
    Sub (Under (localName g i) j) (Under (tagged g) j) :=
  fun _ _ a => ⟨a.left,a.right.left⟩

theorem spareScope {S : Zone} {ts : Signals} (a : InScope S j R) (b : InScope S j ts) :
    InScope S j (spares ts) := by
  unfold spares
  apply app
  · exact everyMap (xs:=ts) (f:=sees (Under S j)) (g:=sees (Under S j)) b liftA (fun _ h => h)
  · cases odd ts
    · exact ⟨a,True.intro⟩
    · exact True.intro

theorem slotScope {S : Zone} {rs : Rows} {tail : Bus} (b : InScope S j rs)
    (t : InScope S j tail) : InScope S j (slots rs tail) := by
  induction rs with
  | nil => exact t
  | cons c cs ih =>
    have r := b.left
    exact ⟨r.left,r.right.left,r.right.right,r.left,r.right.left,r.right.right,ih b.right⟩

theorem backZero (a : Env) (g : Env) (i j : Nat) (x : Wire)
    (h : sees (Under (localName g i) j) x) : cutFee a i x = 0 := by
  unfold cutFee
  cases Nat.lt_or_ge x.id i with
  | inl lt =>
    rw [if_pos lt]
    apply publicZero g a j
    refine ⟨h.left,h.right.left,?_⟩
    exact h.right.right.elim Or.inl
      (fun e => Or.inr (e.elim (fun t => t) (fun t => False.elim (Nat.not_le_of_gt lt t))))
  | inr ge => exact if_neg (fun l => Nat.not_le_of_gt l ge)

structure Layout (d : Input) (u : Env) : Prop where
  rootTag : u 0 = false
  pos : 0 < cutoff d
  grows : cutoff d ≤ (record d).next
  names : InScope (tagged u) (record d).next (owners d)
  pre : InScope (tagged u) (cutoff d) (front d 1).rows
  post : InScope (localName u (cutoff d)) (record d).next (back d).rows
  spare : InScope (localName u (cutoff d)) (record d).next (spares (record d).value)
  budget : ∀ a, valid a (front d 1).rows →
    bill (treeFee a) (front d 1).rows ≤ deviation d.maps.length d.r

theorem globalLayout (d : Input) : ∃ u, Layout d u := by
  cases frontPass d with
  | intro g h =>
    let u := close g (cutoff d)
    let S := localName u (cutoff d)
    have b : Book g (cutoff d) := h.left.book
    have free : Free S false (cutoff d) := scoreFreeNames b
    have rank : InScope S (cutoff d) (front d 1).value := View.move (closeEarlier g _) h.right.right.left
    have sc := scoringRun free rank d.r d.axes
    have tail : InScope S (back d).next (spares (back d).value) :=
      spareScope (raiseScope free.anchor sc.grows) sc.out
    have pre : InScope (tagged u) (cutoff d) (front d 1).rows :=
      View.move (closedFront g (Nat.le_refl _)) h.right.left
    have all : InScope (tagged u) (back d).next
        (slots ((front d 1).rows ++ (back d).rows) (spares (back d).value)) :=
      slotScope (app (raiseScope pre sc.grows) (View.move (closedBack u _ _) sc.rows))
        (View.move (closedBack u _ _) tail)
    have e := recordSplit d
    refine ⟨u,⟨(if_pos b.pos).trans b.zero,b.pos,?_,?_,pre,?_,?_,h.right.right.right⟩⟩
    · rw [e.right.left]; exact sc.grows
    · unfold owners
      rw [e.right.left,e.left,e.right.right]
      exact all
    · rw [e.right.left]; exact sc.rows
    · rw [e.right.left,e.right.right]; exact tail

theorem totalCharge (d : Input) (a : Env) (ok : valid a (record d).rows) :
    weigh (cutFee a (cutoff d)) (owners d) ≤ deviation d.maps.length d.r := by
  cases globalLayout d with
  | intro u l =>
    have e := (recordSplit d).left
    rw [e] at ok
    have f := l.budget a ((joinValid a _ _).mp ok).left
    have same : bill (cutFee a (cutoff d)) (front d 1).rows = bill (treeFee a) (front d 1).rows :=
      billEq l.pre (fun _ h => if_pos h.left)
    unfold owners
    rw [weighSlots,e,billJoin,same,billZero l.post (backZero a u _ _),
        weighZero l.spare (backZero a u _ _),Nat.add_zero]
    exact f
#print axioms scoreFreeNames
#print axioms closeEarlier
#print axioms closedFront
#print axioms closedBack
#print axioms spareScope
#print axioms slotScope
#print axioms backZero
#print axioms globalLayout
#print axioms totalCharge
end SatReview.Gen.Names
