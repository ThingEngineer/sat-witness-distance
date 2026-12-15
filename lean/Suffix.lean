import SourceWords
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {i j r : Nat} {a b : Env}

structure LayoutOK (d : Input) : Prop where
  axis : AxisData d.r d.axes
  pos : 0 < d.r
  fits : d.r ≤ d.n

def scoreZone (d : Input) : Zone := fun k _ => k < d.r ∨ cutoff d ≤ k

theorem cutBound (d : Input) : d.n ≤ cutoff d := by
  have u := (coreDet d).run.grows
  rw [coreNext] at u
  apply Nat.le_trans _ u
  unfold beginAt
  rw [allocated]
  exact Nat.le_add_right (d.extra+1) 2

theorem scoreAccess (o : LayoutOK d) :
    Run (scoreZone d) (cutoff d) (scoring (rankBus d.extra) d.r d.axes) := by
  have h : Free (scoreZone d) false (cutoff d) :=
    ⟨⟨(rankScope d).right,Or.inl o.pos⟩,fun _ e => Or.inr e⟩
  have go (k : Nat) (le : k ≤ d.r-1) :
      Run (scoreZone d) (cutoff d) (conversions (rankBus d.extra) k) := by
    induction k with
    | zero => exact pureRun (x:=([] : Signals)) True.intro
    | succ k ih =>
      have lt : k+1 < d.r := by
        have t := Nat.add_le_add_left le 1
        rw [widthSplit (r:=1) o.pos,Nat.add_comm 1] at t
        exact t
      have less : k < d.extra := Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_le lt o.fits)
      have rd : InScope (scoreZone d) (cutoff d) ((rankBus d.extra).getD (k+1) R) := by
        have e : (rankBus d.extra).getD (k+1) R = plain (k+1) := bitsAt _ [] _ less
        rw [e]
        exact ⟨Nat.lt_of_lt_of_le lt (Nat.le_trans o.fits (cutBound d)),Or.inl lt⟩
      unfold conversions
      rw [steps]
      apply bindRun (ih (Nat.le_of_succ_le le))
      intro j ij acc ha
      apply bindRun (convertRun (h.up ij) (raiseScope rd ij))
      intro l jl u hu
      exact pureRun ⟨hu,raiseScope ha jl⟩
  unfold scoring
  apply bindRun (go _ (Nat.le_refl _))
  intro j ij u hu
  exact terminalsRun (h.up ij) (reversed hu) d.axes

theorem scopeCongr {S : Zone} {rs : Rows} (h : InScope S i rs)
    (same : ∀ k t, S k t → a k = b k) (ok : valid a rs) : valid b rs := by
  have one (x : Wire) (hx : InScope S i x) : readW b x = readW a x := by
    unfold readW
    rw [same x.id x.plain hx.right]
  induction rs with
  | nil => exact True.intro
  | cons c cs ih =>
    refine ⟨?_,ih h.right ok.right⟩
    unfold value
    rw [one c.x h.left.left,one c.y h.left.right.left,one c.z h.left.right.right]
    exact ok.left

theorem scoreLocal (o : LayoutOK d) (ha : valid a (back d).rows) (hb : valid b (back d).rows)
    (low : preserve a b d.r) (k : Nat) (ge : cutoff d ≤ k) (lt : k < (record d).next) :
    a k = b k := by
  let v : Env := fun n => if n < cutoff d then b n else a n
  have eq : ∀ n t, scoreZone d n t → a n = v n := by
    intro n _ h
    cases Nat.lt_or_ge n (cutoff d) with
    | inl e =>
      have u : n < d.r := h.elim (fun v => v) (fun g => False.elim (Nat.not_le_of_gt e g))
      exact (low _ u).symm.trans (if_pos e).symm
    | inr e => exact (if_neg (fun l => Nat.not_le_of_gt l e)).symm
  have ok : valid v (back d).rows := scopeCongr (scoreAccess o).rows eq ha
  have same : preserve b v (cutoff d) := fun _ h => if_pos h
  have q := (scoreDet (rankScope d).right (rankScope d).left o.axis).unique b v hb ok same
  rw [(recordSplit d).right.left] at lt
  have vk : v k = a k := if_neg (fun h => Nat.not_le_of_gt h ge)
  exact vk.symm.trans (q k lt)

theorem sumCongr (f g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumFirst f n = sumFirst g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFirst,sumFirst,h n (Nat.lt_succ_self _),
      ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self _)))]

theorem lossLocal (o : LayoutOK d) (z : Word (owners d).length)
    (ha : valid a (back d).rows) (hb : valid b (back d).rows)
    (low : preserve a b d.r) : reducedLoss d z a = reducedLoss d z b := by
  apply sumCongr
  intro i hi
  let x := (owners d).getD i R
  have xlt : x.id < (record d).next := ownerRange d ⟨i,hi⟩
  have t (y : Wire) (lt : y.id < (record d).next) (s : Bool) :
      slotLoss a (cutoff d) s y = slotLoss b (cutoff d) s y := by
    unfold slotLoss
    rw [low 0 o.pos]
    cases Nat.lt_or_ge y.id (cutoff d) with
    | inl h => rw [if_pos h,if_pos h]
    | inr h => rw [scoreLocal o ha hb low y.id h lt]
  exact t x xlt _
#print axioms cutBound
#print axioms scoreAccess
#print axioms scopeCongr
#print axioms scoreLocal
#print axioms sumCongr
#print axioms lossLocal
end SatReview.Gen.Hist
