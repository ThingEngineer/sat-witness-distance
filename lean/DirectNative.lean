import DirectObserve
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
open Iso.Budget

def extent (c : Clock) (k s : Nat) := frameCap c (k+2)*(s+1)^(c.power+4)

def space (c : Clock) (k L s : Nat) :=
  extent c k s + 4*(pipelineClock c L).bound s

def rawTime (c : Clock) (k L s : Nat) :=
  rate (space c k L s)*(pipelineClock c L).bound s + 1

def rawBudget (c : Clock) (k L : Nat) : Budget (rawTime c k L) :=
  let t := clockBudget (pipelineClock c L)
  let f := clockBudget ⟨frameCap c (k+2),c.power+4⟩
  let d := f.add ((fixed 4).mul t)
  (((d.add (fixed 2)).add d).mul t).add (fixed 1)

theorem fitsPipeline (c : Clock) (k L : Nat) (x a b : Bits) (j : Nat)
    (l : j ≤ leading x) (h : a.length ≤ lengthFor x j) (t : b.length ≤ c.bound x.length) :
    fits (space c k L x.length) (sliced 0 x a b j (zeros (k+5)))
      ((pipelineClock c L).bound x.length) := by
  have r := bankPoly c (k+2) x a b j l h t
  unfold fits at r
  exact Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ _) r) _

-- Entry is the packed sliced bank, immediately after the hash was split.
-- Exits are instrumented with two stops. Every instruction on the direct
-- path is deterministic even with arbitrary code at the voting address.
theorem nativeExact {n : Nat} (g : CNF n) (w : Width g) (q : Chance) (m : Program)
    (V : Listing) (k j : Nat) (a b z tape : Bits) (c : Clock)
    (l : j ≤ n) (h : a.length ≤ hashBits n (j+1)) (t : b.length ≤ c.bound (putCNF g []).length)
    (d : ¬ fitsAddress q (encode g (j+1) a)) :
    let L := Walsh.sideLength q
    let P := pipeline L V
    let x := putCNF g []
    let v := asReply b (recoverOn q m g (j+1) a z)
    rawTime c k L x.length ≤ (rawBudget c k L).clock.bound x.length ∧
      execute (compile (k+10) (close P)) (rawTime c k L x.length)
        (physical (k+10) (close P) (sliced 0 x a b j (zeros (k+5)))) tape =
        (found v,pack (trialReturn P (k+6) j x v).data) := by
  have i : leading (putCNF g []) = n := leadingUnary _ _
  have s : a.length ≤ lengthFor (putCNF g []) j := by rw [lengthFor,i,← hashLength]; exact h
  have u := fitsPipeline c k (Walsh.sideLength q) (putCNF g []) a b j (by rw [i]; exact l) s t
  exact ⟨(rawBudget c k _).covers _,observe (pipelineExact g w q m V k j a b z c l h t d) u _ tape⟩
#print axioms fitsPipeline
#print axioms nativeExact
end SatReview.Gen.Hist.VM.Direct
