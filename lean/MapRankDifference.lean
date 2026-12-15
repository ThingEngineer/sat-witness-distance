import MapRankKeep
namespace SatReview.Gen.Hist.VM.MapRank
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def subtract := each 12 (eat 13)
def sub : Piece := ⟨subtract.code,Forge.price subtract⟩
def front (u f s z q p x : Bits) : Bank := [[],u,f,s,[],[],[],[],z,q,p,x]
theorem cons (v : Bank) (x : Bits) (r : Bank) : v++[x]++r = v++(x::r) := by
  induction v with
  | nil => rfl
  | cons b v ih => exact congrArg (List.cons b) ih
theorem remove (d : Nat) (v : Bank) (i j : Nat) (r : Bank) :
    Forge.Walk d v.length (eat (v.length+1)) i
      (v++(Roster.ticks i::Roster.ticks (j+i)::r))
      (v++([false]::Roster.ticks j::r)) := by
  induction i with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ i ih =>
    have a := dropBit d (v++[Roster.ticks i]) (Roster.ticks (j+i)) r true
    have l : (v++[Roster.ticks i]).length = v.length+1 := by rw [lenCat]; rfl
    rw [l] at a
    rw [MapRank.cons,MapRank.cons] at a
    have t := (once v (Roster.ticks i) (Roster.ticks (j+i+1)::r) a).append ih
    rw [Nat.add_comm 1] at t
    exact t
theorem subOk (u f s z q x : Bits) (i j : Nat) (r : Bank) (l : i ≤ j) :
    let v := front u f s z q (Roster.ticks j) x
    Executes MapRank.sub (v++(Roster.ticks i::Roster.ticks j::r))
      (v++([]::Roster.ticks (j-i)::r)) := by
  let v := front u f s z q (Roster.ticks j) x
  let a := v++(Roster.ticks i::Roster.ticks j::r)
  have h := remove (Flow.mass a) v i (j-i) r
  rw [cancelSub l] at h
  exact Flow.charge (Forge.Walk.exit v [] (Roster.ticks (j-i)::r) h
    (Character.marks (Flow.field (x:=a) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
#print axioms cons
#print axioms remove
#print axioms subOk
end SatReview.Gen.Hist.VM.MapRank
