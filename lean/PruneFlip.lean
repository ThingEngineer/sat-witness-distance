import PruneScore
namespace SatReview.Gen.Hist.VM.Prune
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def clear := (wipe 7 ;; wipe 8) ;; wipe 9
def reverse := Forge.fork 0 (fun v => put 0 (!v) ;; clear)
def flip : Piece := ⟨reverse.code,Forge.price reverse⟩
theorem flipOk (v : Bool) (p m : Bits) (r : Bank) :
    Executes flip (Poll.loaded p m [] 0 0 1 (!v) r) (Poll.result p m v r) := by
  let x := Poll.loaded p m [] 0 0 1 (!v) r
  let d := Flow.mass x
  have l : 1 ≤ d := Flow.field (x:=x) (.head _)
  apply Flow.charge (p:=reverse)
  apply chooseBit [] [] ([]::[]::[]::p::m::[]::Poll.bottom 0 0 1 r) (!v)
    (fun b => put 0 (!b) ;; clear)
  have e : (!(!v)) = v := by cases v <;> rfl
  rw [e]
  exact (Forge.write d [] [] ([]::[]::[]::p::m::[]::Poll.bottom 0 0 1 r) v).next
    (((clearAt [[v],[],[],[],p,m,[]] [false] ([false]::[true]::r) l).next
      (clearAt [[v],[],[],[],p,m,[],[]] [false] ([true]::r) l)).next
      (clearAt [[v],[],[],[],p,m,[],[],[]] [true] r l))
def compareOne := Flow.join Poll.Copy (Flow.join Poll.load (Flow.join scoreCode flip))
theorem compareOk (d : Input) (i : Nat) (x : Bits) (n : Nat) (r : Bank) :
    let p := Ballot.predictions d i
    let m := Roster.ticks n
    let w := packetWord x []
    Executes compareOne (Poll.CopyInput p m w (Roster.ticks 0) r)
      (Poll.result p m (selected d i x n) (w::Roster.ticks 0::r)) := by
  let p := Ballot.predictions d i
  let m := Roster.ticks n
  let t := packetWord x []::Roster.ticks 0::r
  exact Flow.link (Poll.CopyOk _ _ _ _ _)
    (Flow.link (Poll.loadOk p m x [] 0 0 1 t)
      (Flow.link (tested d i x n (p::m::[]::Poll.bottom 0 0 1 t)) (flipOk _ _ _ t)))
#print axioms flipOk
#print axioms compareOk
end SatReview.Gen.Hist.VM.Prune
