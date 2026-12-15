import SearchRanksDecision
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def desk {n : Nat} (g : CNF n) (w : Nat) (ms : List MapData) (x a : Nat) (r : Bank) :=
  LoadInput (Roster.ticks (2^w)) (Roster.ticks n) (putCNF g []) (Forge.binary x)
    (putList putMap ms []) (answer g w ms a) r
def unit := Rounds.unit attempt ;; increment 17
def code := each 20 SearchRanks.unit
variable {n w k i : Nat} {ms : List MapData} (g : CNF n)
theorem attemptOk (h : Width g) (c : Chain w ms k (2^n)) (l : i < k) (r : Bank) :
    Executes attempt (desk g w ms i i r) (desk g w ms i (i+1) r) := by
  let p := Roster.ticks (2^w)
  let y := putCNF g []
  let t := putList putMap ms []
  let x := Forge.binary i
  let u := answer g w ms i
  let a := rebuild w ms i
  have v := LoadOk p (Roster.ticks n) y x t u r
  have z := Candidate.checkRank g h c l (x::t::u::r)
  rw [desk,desk,answerStep]
  exact Flow.link v (Flow.link z (decideOk _ (packetWord (Direct.word n a) []) p
    (Roster.ticks n) y x t u r))
def prior (g : CNF n) (w : Nat) : Bank :=
  [[],[],[],[],[],[],[],[],[],[],[],[],[],[],Roster.ticks (2^w),Roster.ticks n,putCNF g []]
theorem one {d : Nat} (h : Width g) (c : Chain w ms k (2^n)) (l : i < k)
    (j : Nat) (r : Bank) (p : Flow.mass (desk g w ms i i (Roster.ticks j::r)) ≤ d)
    (f : i ≤ d) :
    Forge.Walk d 20 SearchRanks.unit 1 (desk g w ms i i (Roster.ticks (j+1)::r))
      (desk g w ms (i+1) (i+1) (Roster.ticks j::r)) := by
  let t := Roster.ticks j::r
  have v : Good d (Rounds.unit attempt) (desk g w ms i i t) (desk g w ms i (i+1) t) :=
    ⟨Runs.grow (attemptOk g h c l t) (monotoneClock attempt.clock p)⟩
  have a := incrementOk f (prior g w) (putList putMap ms []::answer g w ms (i+1)::t)
  exact once (desk g w ms i i []) (Roster.ticks j) r (v.next a)
#print axioms attemptOk
#print axioms one
end SatReview.Gen.Hist.VM.SearchRanks
