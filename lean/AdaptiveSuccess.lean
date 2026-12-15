import FirstLoss
namespace SatReview.Gen.Hist
open Names
variable {S : Type} {t A : Nat}

theorem riskToSuccess (p : 0 < A) (f : Bits → Bool)
    (h : 16*A*failures t f ≤ A*tapes t) : AtLeast 15 16 t (fun b => f b = true) := by
  let ok := coinTotal t (fun b => bit (f b))
  let bad := failures t f
  have e : ok + bad = tapes t := totalTapes t f
  rw [Nat.mul_comm 16,Rank.reassoc] at h
  have u : 16*bad ≤ tapes t := Nat.le_of_mul_le_mul_left h p
  refine ⟨_,tallyBits f t,?_⟩
  have r : 15*tapes t + 16*bad ≤ 16*tapes t := by
    rw [Nat.succ_mul 15 (tapes t)]
    exact Nat.add_le_add_left u _
  have v : 16*tapes t = 16*ok + 16*bad := by rw [← e,Nat.mul_add]
  rw [v,Nat.add_comm _ (16*bad),Nat.add_comm (16*ok)] at r
  exact plusCancel r

def stageOK (p : Chance) (A t : Nat) (step : S → Bits → S)
    (live : Nat → S → Prop) :=
  ∀ j s, live (j+1) s →
    ∃ w, ∃ success : Bits → Prop, ∃ mark : Bits → Bool,
      sampleSize p A*w ≤ t ∧
      AtLeast p.num p.den w success ∧
      (∀ b : Bits, b.length = w → success b → mark b = false) ∧
      ∀ b : Bits, b.length = t → stageMark p A w mark (b.take (sampleSize p A*w)) = false →
        live j (step s b)

theorem adaptiveSuccess (p : Chance) (pos : 0 < A) (step : S → Bits → S)
    (finish : S → Bool) (live : Nat → S → Prop)
    (done : ∀ s, live 0 s → finish s = true)
    (stage : stageOK p A t step live) (s : S) (start : live A s) :
    AtLeast 15 16 (A*t) (fun b => adaptive t step finish A s b = true) := by
  apply riskToSuccess pos
  apply firstLoss step finish live done _ A s start
  intro j x h
  cases stage j x h with
  | intro w u =>
    cases u with
    | intro event v =>
      cases v with
      | intro mark z =>
        have r := stageRisk p pos z.right.left z.right.right.left
        exact ⟨fun b => stageMark p A w mark (b.take (sampleSize p A*w)),
          padRisk z.left _ r,z.right.right.right⟩
#print axioms riskToSuccess
#print axioms adaptiveSuccess
end SatReview.Gen.Hist
