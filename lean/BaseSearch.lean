import Schedule
namespace SatReview.Gen.Hist
open Names
variable {s L h e : Nat} {b : Block}

def startInput (g : CNF (e+1)) (x : Axis) : Input :=
  input g (pairLength x) (2^(e+1)) [] [(x,x)]

theorem startLegal {g : CNF (e+1)} {x : Axis} (width : Width g)
    (fit : pairLength x ≤ e+1) : Legal (startInput g x) g :=
  ⟨rfl,width,Nat.lt_of_le_of_lt fit (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)),Chain.start _⟩

theorem startReady {g : CNF (e+1)} {x : Axis} {D : Nat} (fit : pairLength x ≤ e+1)
    (word : e+1+2 ≤ D) (clauses : g.length ≤ D) : Ready (startInput g x) x D :=
  ⟨rfl,rfl,fit,word,Nat.le_trans (Nat.le_of_eq (sourceSize g)) clauses⟩

def searchResult (D : Nat) (base : Input) (g : CNF base.n) (m : Program) :=
    let step := driver (cutoffLoss (constantGap D))
    let last := finalState (D^10) step (answersOf m) base
    last.maps.length < cap (D^10) base ∧ last.limit < threshold base ∧
      ((∃ w, solve (D^10) step (answersOf m) base g = some w) ↔ Has g)

theorem scheduledSearch {g : CNF (e+1)} {radius : Radius} (r : SizedBlock b s L)
    (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L)
    (width : Width g) (fit : pairLength (repeated b h) ≤ e+1)
    (word : e+1+2 ≤ (2^s)^h) (clauses : g.length ≤ (2^s)^h)
    (f : marginFits (startInput g (repeated b h)) ((2^s)^h) radius)
    (m : Program) (ok : correctOn m radius) :
    searchResult ((2^s)^h) (startInput g (repeated b h)) g m := by
  have u := startReady fit word clauses
  have v := readyLayout u (repeatTest r hp)
  exact netSearch (startLegal width fit) v rfl (powerPositive (powerPositive (powPos _) _) _)
    (readyTest r hp p lp u f) m ok

theorem halfFits (base : Input) (D : Nat) : marginFits base D Half := by
  intro _ _ _ _ _
  exact ⟨0,slackHalf _,Nat.zero_le _⟩

theorem scheduledHalf {g : CNF (e+1)} (r : SizedBlock b s L)
    (hp : 0 < h) (p : 20 ≤ s) (lp : 18 ≤ L)
    (width : Width g) (fit : pairLength (repeated b h) ≤ e+1)
    (word : e+1+2 ≤ (2^s)^h) (clauses : g.length ≤ (2^s)^h)
    (m : Program) (ok : correctOn m Half) :
    searchResult ((2^s)^h) (startInput g (repeated b h)) g m :=
  scheduledSearch r hp p lp width fit word clauses (halfFits _ _) m ok

#print axioms startLegal
#print axioms startReady
#print axioms scheduledSearch
#print axioms halfFits
#print axioms scheduledHalf
end SatReview.Gen.Hist
