import SearchRanksLeave
namespace SatReview.Gen.Hist.VM.SearchRanks
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def act (b : Bool) := Rounds.unit (if b then Replace else Leave)
def choice := Forge.fork 5 act
def decideHit : Piece := ⟨choice.code,Forge.price choice⟩
def result (b : Bool) (z p n y x t u : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::[b]::z::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r
theorem decideOk (b : Bool) (z p n y x t u : Bits) (r : Bank) :
    Executes decideHit (SearchRanks.result b z p n y x t u r)
      (LoadInput p n y x t (if b then z else u) r) := by
  let tail := z::[]::[]::[]::[]::[]::[]::[]::p::n::y::x::t::u::r
  let h : Bank := [[],[],[],[],[]]
  have e : Executes (if b then Replace else Leave) (h++([]::tail))
      (LoadInput p n y x t (if b then z else u) r) := by
    cases b with
    | true => exact ReplaceOk z p n y x t u r
    | false => exact LeaveOk z p n y x t u r
  apply Flow.charge (p:=choice)
  exact chooseBit h [] tail b act ⟨Runs.grow e
    (monotoneClock (if b then Replace else Leave).clock (MapRank.extraBit tail b (arena h)))⟩
def attempt := Flow.join Load (Flow.join Candidate.machine decideHit)
def saved (w n : Nat) (ms : List MapData) : Option Nat → Bits
  | none => []
  | some j => packetWord (Direct.word n (rebuild w ms j)) []
def answer {n : Nat} (g : CNF n) (w : Nat) (ms : List MapData) (i : Nat) :=
  saved w n ms (Hist.scan g w ms i)
theorem answerStep {n : Nat} (g : CNF n) (w : Nat) (ms : List MapData) (i : Nat) :
    answer g w ms (i+1) =
      if eval (asBit (rebuild w ms i)) g then packetWord (Direct.word n (rebuild w ms i)) []
      else answer g w ms i := by
  rw [answer,Hist.scan]
  cases eval (asBit (rebuild w ms i)) g <;> rfl
#print axioms decideOk
#print axioms answerStep
end SatReview.Gen.Hist.VM.SearchRanks
