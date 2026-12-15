import RestoreRankCount
namespace SatReview.Gen.Hist.VM.RestoreRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def openCode := Pop ;; RestoreRank.count
def prepare : Piece := ⟨openCode.code,Forge.price openCode⟩
def step := Flow.join RestoreRank.prepare MapRank.machine
def cellsAt (x : Nat) (t : Bits) (w : Nat) (r : Bank) :=
  MapRank.result x t (Roster.ticks (2^w)::r)
theorem stepOk {w : Nat} {m : MapData} (h : Table w m) (x : Nat) (z : Bits) (r : Bank) :
    Executes step (cellsAt x (putMap m z) w r) (cellsAt (phi w m x) z w r) := by
  let a := cellsAt x (putMap m z) w r
  let q := Forge.binary m.q
  let p := Roster.ticks (2^w)
  let t := putList putNumber m.kept z
  have u := Matrix.divide q t (d:=Flow.mass a) (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
  have g := PopOk (Forge.binary x) q t p r u.left u.right (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
  have f := countOk (Forge.binary x) z ([]::t::q::p::[]::[]::[]::p::r) m.kept u.right
  exact Flow.link (Flow.charge (g.next f)) (MapRank.compute h x z (p::r))
def unit := Rounds.unit step
def code := each 8 RestoreRank.unit
def left (x : Nat) : Bank := [[],Forge.binary x,[],[],[],[],[],[]]
def right (w : Nat) (r : Bank) : Bank := []::[]::[]::[]::[]::Roster.ticks (2^w)::r
theorem one {d w : Nat} {m : MapData} (h : Table w m) (x : Nat) (z : Bits) (r : Bank)
    (l : Flow.mass (cellsAt x (putMap m z) w r) ≤ d) :
    Forge.Walk d 8 RestoreRank.unit 1 (cellsAt x (true::putMap m z) w r)
      (cellsAt (phi w m x) z w r) := by
  have t : Good d RestoreRank.unit (cellsAt x (putMap m z) w r) (cellsAt (phi w m x) z w r) :=
    ⟨Runs.grow (stepOk h x z r) (monotoneClock step.clock l)⟩
  exact once (RestoreRank.left x) (putMap m z) (RestoreRank.right w r) t
#print axioms stepOk
#print axioms one
end SatReview.Gen.Hist.VM.RestoreRank
