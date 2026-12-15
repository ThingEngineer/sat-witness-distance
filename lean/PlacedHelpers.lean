import PlacedGrid
namespace SatReview.Gen.Hist
open Names
variable {d : Input} {p j k : Nat} {s : PairSite} {b : Box}

theorem placedSame (l : LayoutOK d) (z : Word (owners d).length) (p j k t u : Nat)
    (a : cutoff d ≤ k → evenScore d (placeChunk p j t) k = evenScore d (placeChunk p j u) k) :
    placedCharge d z p j k t = placedCharge d z p j k u :=
  sameCost z ((evenRoot l _).trans (evenRoot l _).symm) a

theorem placedConverter (l : LayoutOK d) (z : Word (owners d).length)
    (p j : Nat) (h : Aligned (bitsUsed s.x) b)
    (lt : k < (converted d).next) :
    diag (placedCharge d z p j k) b = off (placedCharge d z p j k) b := by
  apply eitherLine
  cases Nat.lt_or_ge k (cutoff d) with
  | inl r =>
    have eq := fun t v => placedSame l z p j k t v (fun a => False.elim (Nat.not_le_of_gt r a))
    exact Or.inr ⟨eq _ _,eq _ _⟩
  | inr r =>
    cases Nat.le.dest r with
    | intro i eq =>
      rw [← eq,busStart] at lt
      have v := Rank.cancelLt lt
      have f (t a : Nat) (e : digit (placeChunk p j t) i = digit (placeChunk p j a) i) :
          placedCharge d z p j k t = placedCharge d z p j k a := by
        apply placedSame l
        intro _
        rw [← eq,evenConverted l _ _ v,evenConverted l _ _ v,e]
      cases Nat.lt_or_ge i (p*j) with
      | inl g =>
        have m (t : Nat) : digit (placeChunk p j t) i = digit 0 i := lowDigit _ _ 0 _ g
        exact Or.inr ⟨f _ _ ((m _).trans (m _).symm),f _ _ ((m _).trans (m _).symm)⟩
      | inr g =>
        cases Nat.le.dest g with
        | intro n en =>
          have m (t a : Nat) (e : digit t n = digit a n) :
              placedCharge d z p j k t = placedCharge d z p j k a :=
            f _ _ (by rw [← en,placedDigit,placedDigit,e])
          cases Nat.lt_or_ge n (bitsUsed s.x) with
          | inl q => exact Or.inl ⟨m _ _ (h.west n q),m _ _ (h.east n q)⟩
          | inr q =>
            cases Nat.le.dest q with
            | intro t et =>
              exact Or.inr ⟨m _ _ (by rw [← et]; exact h.north t),
                m _ _ (by rw [← et]; exact h.south t)⟩

theorem placedAxes (l : LayoutOK d) (z : Word (owners d).length)
    (a : SiteOK d (p*j) s) (h : Aligned (bitsUsed s.x) b)
    (lo : s.start ≤ k) (hi : k < s.rightRun.next) :
    diag (placedCharge d z p j k) b = off (placedCharge d z p j k) b := by
  apply eitherLine
  cases Nat.lt_or_ge k s.leftRun.next with
  | inl v =>
    have f (t u : Nat) (g : lowSame (bitsUsed s.x) t u) :
        placedCharge d z p j k t = placedCharge d z p j k u := by
      apply placedSame l
      intro _
      exact (siteLeft a l (by intro r q; rw [placedDigit,placedDigit,g r q])).left _ lo v
    exact Or.inl ⟨f _ _ h.west,f _ _ h.east⟩
  | inr v =>
    have f (t u : Nat) (g : highSame (bitsUsed s.x) t u) :
        placedCharge d z p j k t = placedCharge d z p j k u := by
      apply placedSame l
      intro _
      exact (siteRight a l (by intro r _; rw [Nat.add_assoc,placedDigit,placedDigit,g r])).left _ v hi
    exact Or.inr ⟨f _ _ h.north,f _ _ h.south⟩
#print axioms placedSame
#print axioms placedConverter
#print axioms placedAxes
end SatReview.Gen.Hist
