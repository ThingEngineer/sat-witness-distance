import SeriesStep
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
variable {n L s : Nat} {a : JobH} {g : Bits} {f : CNF n} {r : Bank}
theorem loop (h : Valid a g f L) (b : Cover a g (putCNF f []) r s)
    (k : Nat) (l : k ≤ a.maps.length) :
    Forge.Walk (space s) 29 (unit L) k (progress a g (putCNF f []) 0 r)
      (progress a g (putCNF f []) k r) := by
  induction k with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih => exact (ih (Nat.le_of_succ_le l)).append (oneStep h b l)

def input (a : JobH) (g f : Bits) (r : Bank) :=
  Rebuild.bank a.e a.i a.n a.j a.x g (f::putList putMap a.maps []::r)
def history (a : JobH) := Gen.history (consts a.e) (a.n+1) a.j a.maps a.x a.i
def full (a : JobH) (g : Bits) :=
  tape (historyLog (consts a.e) (a.n+1) a.j a.maps a.x a.i).gates g
def output (a : JobH) (g f : Bits) (r : Bank) :=
  Rebuild.bank a.e (history a).next a.n a.j (history a).value (full a g) (f::[]::r)

theorem endStream (ms : List MapData) : ms.drop ms.length = [] := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem generate (h : Valid a g f L) (b : Cover a g (putCNF f []) r s) :
    Good (space s) (code L) (input a g (putCNF f []) r) (output a g (putCNF f []) r) := by
  have p := loop h b a.maps.length (Nat.le_refl _)
  have l : a.maps.length ≤ s :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (listMinimum putMap mapMonotone a.maps []) b.history)
  have v := Forge.Walk.exit (state a g (putCNF f []) a.maps.length) [] r
    (k:=a.maps.length) (d:=space s) (p:=unit L) (y:=progress a g (putCNF f []) 0 r)
  have e : encoded a a.maps.length = [false] := by rw [encoded,endStream]; rfl
  have u : progress a g (putCNF f []) a.maps.length r =
      state a g (putCNF f []) a.maps.length ++ ([false]::r) := by rw [progress,e]
  rw [u] at p
  have t := v p (Nat.le_trans l (Nat.le_add_left _ _))
  have z : state a g (putCNF f []) a.maps.length ++ ([]::r) = output a g (putCNF f []) r := by
    rw [state,traceH,lastLog]
    rfl
  rw [z] at t
  exact t
#print axioms loop
#print axioms endStream
#print axioms generate
end SatReview.Gen.Hist.VM.Series
