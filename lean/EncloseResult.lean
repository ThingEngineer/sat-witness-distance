import EncloseUnpack
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def boundary (h : Head) (t : Nat) (u v : Bits) :=
  v::[]::[]::[]::Harvest.done h t [] u []
def tag {n : Nat} : Option (Word n) → Bits
  | none => []
  | some w => true::serialize n (SatReview.extend n w)
def result := reader 19 0 true
theorem resultOk {n : Nat} (h : Head) (t : Nat) (a : Option (Word n)) :
    Active.RunsOn result (boundary h t (SearchRanks.word a) []) (boundary h t [] (tag a)) := by
  let R := VM.zeros 33
  have p : PairAt 19 0 (boundary h t) :=
    ⟨fun v => ⟨[v,[],[],[],h.x,h.y,h.tape,h.level,tally t,[],[],[],tally (Schedule.span h.y),
      tally (Schedule.width h.y),tally (counts h.y).fst,[],[],[],[]],R,rfl,fun _ => rfl⟩,
     fun u => ⟨[],[]::[]::[]::Harvest.done h t [] u [],rfl,fun _ => rfl⟩⟩
  cases a with
  | none =>
    have k := popPort (show At (readCode 19 0 true) 0 (.take 19 5 4 1) from rfl) (p.left []) []
    exact k.weaken (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _))
      ((lin 3 2).covers _))
  | some w =>
    apply readOk p true (serialize n (SatReview.extend n w)) []
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))
#print axioms resultOk
end SatReview.Gen.Hist.VM.Enclose
