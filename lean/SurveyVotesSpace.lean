import SurveyVotesStep
namespace SatReview.Gen.Hist.VM.SurveyVotes
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def index (w : Nat) : Nat → Bits
  | 0 => Character.dec (Direct.word w 0)
  | i+1 => Direct.word w i
theorem decIndex (w i : Nat) (e : i < 2^w) :
    Character.dec (Direct.word w i) = index w i := by
  cases i with
  | zero => rfl
  | succ i => exact Character.lower w (i+1) (Nat.succ_pos _) e
theorem initial (w : Nat) : index w (2^w) = ones w := by
  have a := Character.first w
  have p := Walsh.expLarge w
  cases e : 2^w with
  | zero => rw [e] at p; cases p
  | succ i => rw [e] at a; exact a
def desk (s : Tape) (k : Nat) (z : Bits) (r : Bank) :=
  row s (index s.width k) z (Roster.ticks k::r)
def space (u : Nat) := (2*(u+1)+1)*26+u
def spaceCost : Budget space :=
  together ((together ((Budget.fixed 2).mul (together Budget.size (Budget.fixed 1)))
    (Budget.fixed 1)).mul (Budget.fixed 26)) Budget.size
structure Cover (s : Tape) (u : Nat) (r : Bank) : Prop where
  width : s.width ≤ u
  margin : s.margin.length ≤ u
  records : s.records.length ≤ u
  count : s.count.length ≤ u
  gates : s.gates.length ≤ u
  owners : s.owners.length ≤ u
  extra : (VM.pack r).length ≤ u
variable {s : Tape} {u k : Nat} {r : Bank} {z : Bits}
theorem paid (h : Cover s u r) (l : z.length+(k+1) ≤ u) :
    Flow.mass (row s (Direct.word s.width k) z (Roster.ticks k::r)) ≤ space u := by
  let cells := arena (row s (Direct.word s.width k) z [Roster.ticks k])
  have hw : (Direct.word s.width k).length ≤ u := Nat.le_trans (Nat.le_of_eq (serializeLength _ _)) h.width
  have hz := Nat.le_trans (Nat.le_add_right _ _) l
  have ht : (Roster.ticks k).length ≤ u := by
    rw [Roster.ticks,markersLen]
    exact Nat.le_trans (Nat.le_add_left _ _) l
  have a := h.margin
  have b := h.records
  have c := h.count
  have d := h.gates
  have e := h.owners
  have g : ∀ v, v ∈ cells → v.length ≤ u+1 := by
    repeat (apply Series.cell; first | exact Nat.zero_le _ | apply Nat.le.step; assumption)
    intro y hy
    cases hy
  exact Nat.le_trans (Series.rooms cells r g) (Nat.add_le_add_left h.extra _)
#print axioms decIndex
#print axioms initial
#print axioms paid
end SatReview.Gen.Hist.VM.SurveyVotes
