import RoundsLoop
namespace SatReview.Gen.Hist.VM.Rounds
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def device (q : Chance) (m : Program) (p : Piece) : Piece :=
  let a := Rounds.code p
  ⟨a.code,(applyBudget (Forge.price a) (accounts (envelope q m).clock)).clock⟩
def machine (q : Chance) (m : Program) := device q m (Guarded.machine q m)
def beginAt (q : Chance) (m : Program) (d : Input) (y x j s b : Bits) (r : Bank) :=
  Rounds.input x y b j s (blockWidthFor q m d) (stageCap q d) (startStage d) r
def endAt (q : Chance) (m : Program) (d : Input) (y x j s b : Bits) (r : Bank) :=
  let t := blockWidthFor q m d
  Active.bank ⟨x,y,b.drop (coinBudget q m d),j⟩ t s (lastVote q t m d b) ([]::r)
theorem paid (q : Chance) (m : Program) (p : Piece) (u : Nat) :
    (Rounds.code p).bill (space (bound q m u)) ≤ (device q m p).clock.bound u := by
  let a := Rounds.code p
  have h := Nat.le_trans (a.paid.covers _) (monotoneClock (Forge.price a) (within q m u))
  exact Nat.le_trans h ((applyBudget (Forge.price a) (accounts (envelope q m).clock)).covers u)
theorem runLoop {n : Nat} (g : CNF (n+1)) (q : Chance) (m : Program)
    (width : Width g) (l : fitsAddress q g) (b : Bits) (e : coinBudget q m (instanceAt q g) ≤ b.length)
    (x j s : Bits) (r : Bank) :
    let d := instanceAt q g
    let y := putCNF g []
    Executes (machine q m) (beginAt q m d y x j s b r) (endAt q m d y x j s b r) := by
  let d := instanceAt q g
  let y := putCNF g []
  let t := blockWidthFor q m d
  let k := stageCap q d
  let v := startStage d
  let u := Flow.mass (beginAt q m d y x j s b r)
  let D := space (bound q m u)
  have h := fits x y b j s t k v r
  have z := tail x y b j s t k v r
  have a := walk g q m width l b e x j s r h z k 0 (Nat.add_zero k)
  dsimp only at a
  rw [state,current] at a
  dsimp only at a
  rw [Nat.zero_mul] at a
  have jx : k ≤ D := Nat.le_trans (count k r z)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have f := Forge.Walk.exit (current q m d y x j s b k []) [] r a jx
  exact f.sound.grow (paid q m (Guarded.machine q m) u)
#print axioms paid
#print axioms runLoop
end SatReview.Gen.Hist.VM.Rounds
