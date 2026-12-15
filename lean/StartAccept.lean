import StartParts
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
theorem testMeaning (d : Input) (a : Env) :
    valid a (tested d) ↔ Pins (constants d.extra) a ∧ valid a (cmp d).rows ∧
      readW a (cmp d).value.snd = false := by
  let p := constants d.extra
  let i := Hist.beginAt d
  let z := pinFalse a p.zero i
  let o := pinTruth a p.one i
  let t := pinFalse a (cmp d).value.snd (cmp d).next
  rw [testRows]
  have f := joinValid a (allocate d.extra 1).rows
    ((force (neg p.zero) i).rows ++ ((force p.one i).rows ++
      ((cmp d).rows ++ (force (neg (cmp d).value.snd) (cmp d).next).rows)))
  have g := joinValid a (force (neg p.zero) i).rows
    ((force p.one i).rows ++ ((cmp d).rows ++ (force (neg (cmp d).value.snd) (cmp d).next).rows))
  have k := joinValid a (force p.one i).rows
    ((cmp d).rows ++ (force (neg (cmp d).value.snd) (cmp d).next).rows)
  have u := joinValid a (cmp d).rows (force (neg (cmp d).value.snd) (cmp d).next).rows
  constructor
  · intro h
    have b := g.mp (f.mp h).right
    have c := k.mp b.right
    have q := u.mp c.right
    exact ⟨⟨z.mp b.left,o.mp c.left⟩,q.left,t.mp q.right⟩
  · intro h
    exact f.mpr ⟨allocationValid _ _,g.mpr ⟨z.mpr h.left.left,k.mpr ⟨o.mpr h.left.right,
      u.mpr ⟨h.right.left,t.mpr h.right.right⟩⟩⟩⟩

theorem belowLimit (d : Input) (a : Env) (fit : d.limit < 2^d.w)
    (p : Pins (constants d.extra) a) (u : valid a (cmp d).rows) :
    readW a (cmp d).value.snd = false ↔ readRank a d.extra < d.limit := by
  have f : readW a (cmp d).value.snd = true ↔ d.limit ≤ unsigned a (extended d.extra) :=
    (compareNumber (i:=Hist.beginAt d) p (extendedSize d.extra) fit u).left
  rw [extendedValue _ _ p] at f
  constructor
  · intro h
    cases Nat.lt_or_ge (readRank a d.extra) d.limit with
    | inl l => exact l
    | inr l => cases h.symm.trans (f.mpr l)
  · intro l
    cases e : readW a (cmp d).value.snd with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt l (f.mp e))
#print axioms testMeaning
#print axioms belowLimit
end SatReview.Gen.Hist.VM.Start
