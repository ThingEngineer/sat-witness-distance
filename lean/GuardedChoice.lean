import GuardedSkip
namespace SatReview.Gen.Hist.VM.Guarded
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def branch (p : Piece) : Forge.Block := ⟨(rebase 4 p.code),_,accounts p.clock⟩
def pick (p : Piece) (b : Bool) := if b then branch p else branch Guarded.skip
def choose (p : Piece) := Forge.fork 15 (pick p)
def choice (p : Piece) : Piece := ⟨(choose p).code,Forge.price (choose p)⟩
def checked (h : Head) (t : Nat) (s : Bits) (v : HistoryState) (b : Bool) (r : Bank) :=
  context h t s ++ arena (registered b h.y v r)
theorem launch {p : Piece} {x y : Bank} {d : Nat}
    (h : Active.RunsOn p x y) (l : (VM.pack x).length ≤ d) :
    Good d (branch p) x y :=
  ⟨(runSafe [[],[],[],[]] h).grow (monotoneClock p.clock l)⟩
def left (h : Head) (t : Nat) (s : Bits) := context h t s ++ [[],[],[],[]]
def right (h : Head) (v : HistoryState) (r : Bank) := h.y::historyBits v::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::r
theorem fee (a : Bank) (r : Bank) (b : Bool) :
    (VM.pack (a++([]::r))).length ≤ Flow.mass (a++([b]::r)) := by
  apply Nat.le_trans _ (packedTail [[],[],[],[]] (a++([b]::r)))
  induction a with
  | nil =>
    show (VM.pack ([]::r)).length ≤ (VM.pack ([b]::r)).length
    rw [frameCost,frameCost]
    exact Nat.add_le_add_right (by decide : 1 ≤ 3) _
  | cons x xs ih =>
    rw [List.cons_append,List.cons_append,frameCost,frameCost]
    exact Nat.add_le_add_left ih _
theorem branchOk (h : Head) (t : Nat) (s : Bits) (v : HistoryState) (b : Bool) (r : Bank)
    (p : Piece) (z : Bank) (g : Active.RunsOn (if b then p else Guarded.skip) (Active.bank h t s v r) z) :
    Executes (choice p) (checked h t s v b r) z := by
  have l := fee (left h t s) (right h v r) b
  apply Flow.charge (p:=choose p)
  apply chooseBit (left h t s) [] (right h v r) b (pick p)
  cases b <;> exact launch g l
#print axioms launch
#print axioms fee
#print axioms branchOk
end SatReview.Gen.Hist.VM.Guarded
