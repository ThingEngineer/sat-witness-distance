import MapRankTail
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def choose (b : Bool) := Rounds.unit (if b then Full else Tail)
def select := Forge.fork 2 MapRank.choose
def route : Piece := ⟨MapRank.select.code,Forge.price MapRank.select⟩
def data (a c n z : Bits) (r : Bank) :=
  a::c::[]::[]::[]::[]::n::[]::z::[]::[]::[]::[]::[]::r
theorem extraBit (t : Bank) (v : Bool) (a : Bank) :
    (VM.pack (a++([]::t))).length ≤ (VM.pack (a++([v]::t))).length := by
  induction a with
  | nil =>
    show (VM.pack ([]::t)).length ≤ (VM.pack ([v]::t)).length
    rw [frameCost,frameCost]
    exact Nat.add_le_add_right (by decide : 1 ≤ 3) _
  | cons b a ih =>
    rw [List.cons_append,List.cons_append,frameCost,frameCost]
    exact Nat.add_le_add_left ih _
theorem switch (v : Bool) (u s z q p x m : Bits) (r : Bank) :
    Executes MapRank.route (front u [v] s z q p x ++ ([]::m::r))
      (if v then data s u p z r else data q x m z r) := by
  let t := s::[]::[]::[]::[]::z::q::p::x::[]::m::r
  have h : Executes (if v then Full else Tail) ([[],u]++([]::t))
      (if v then data s u p z r else data q x m z r) := by
    cases v with
    | true => exact FullOk u s z q p x m r
    | false => exact TailOk u s z q p x m r
  have a : Flow.mass ([[],u]++([]::t)) ≤ Flow.mass ([[],u]++([v]::t)) := by
    exact extraBit t v [[],[],[],[],[],u]
  apply Flow.charge (p:=MapRank.select)
  exact chooseBit [[],u] [] t v MapRank.choose
    ⟨Runs.grow h (monotoneClock (if v then Full else Tail).clock a)⟩
#print axioms extraBit
#print axioms switch
end SatReview.Gen.Hist.VM.MapRank
