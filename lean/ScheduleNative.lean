import ScheduleReduction
namespace SatReview.Gen.Hist.VM.Schedule
open Names Iso Aff Selector
-- Instrument the single return with a successful stop.
def closed (P : Listing) := P.map (relocate 0) ++ [Ins.halt true]

theorem distanceEq (b : Bank) : distance b = 2*(pack b).length+2 := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    rw [distance,ih,pack,frameLength,Nat.mul_add,Nat.mul_succ,← Rank.reassoc,
      Nat.add_comm 1,← Nat.add_assoc]

theorem stop (P : Listing) : At (closed P) P.length (.halt true) := by
  have h := (placedParts (a:=P.map (relocate 0)) (b:=[Ins.halt true]) (placed (closed P))).right
  rw [mapLen,Nat.zero_add] at h
  exact h 0 _ rfl

def space (d : Clock) (n : Nat) := 2*n+2+4*d.bound n
def rawTime (d : Clock) (n : Nat) := rate (space d n)*d.bound n+1

def nativeFee (d : Clock) : Budget (rawTime d) :=
  let a := ((Budget.fixed 2).mul Budget.size).add (Budget.fixed 2)
  let t := clockBudget d
  let f := a.add ((Budget.fixed 4).mul t)
  (((f.add (Budget.fixed 2)).add f).mul t).add (Budget.fixed 1)

theorem native {P : Listing} {x y : Bank} {n : Nat} (r : Runs P x n y) (d : Clock)
    (l : n ≤ d.bound (pack x).length) (k : Nat) (tape : Bits) :
    let s := (pack x).length
    rawTime d s ≤ (nativeFee d).clock.bound s ∧
    execute (compile k (closed P)) (rawTime d s) (physical k (closed P) ⟨0,x⟩) tape =
      (true,pack y) := by
  have h : Includes (closed P) 0 P :=
    (placedParts (a:=P.map (relocate 0)) (b:=[Ins.halt true]) (placed (closed P))).left
  have u := (r.grow l).atPC h
  rw [Nat.zero_add] at u
  have a : fits (space d (pack x).length) ⟨0,x⟩ (d.bound (pack x).length) := by
    unfold fits size space
    dsimp only
    rw [distanceEq]
    exact Nat.le_refl _
  refine ⟨(nativeFee d).covers _,?_⟩
  cases routePath k u a with
  | intro t b =>
    cases Nat.le.dest b.left with
    | intro m eq =>
      rw [rawTime,← eq,Nat.add_assoc,runPath b.right]
      exact haltExec (s:=physical k (closed P) ⟨P.length,y⟩)
        (linked k (stop P) 0 (.stop true) rfl) (m+1) (Nat.succ_pos _) _
#print axioms distanceEq
#print axioms stop
#print axioms native
end SatReview.Gen.Hist.VM.Schedule
