import CanopyExpand
namespace SatReview.Gen.Hist.VM.Canopy
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove
def seed := Start.twin 9 10 ;; put 7 false ;; put 7 true

theorem seedOk {d : Nat} (g : Bits) (i : Nat) (m : Bits) (r : Bank) (hm : m.length ≤ d) :
    Good d seed (g::evenKey i::[]::[]::[]::[]::[]::[]::[]::m::[]::r) (g::evenKey i::[]::[]::[]::[]::[]::(true::(false::[]))::[]::m::m::r) := by
  have h0 := twinOk (i:=8) (j:=9) (F:=fun U V => evenKey i::[]::[]::[]::[]::[]::[]::[]::U::V::r)
    ⟨fun V => ⟨[evenKey i,[],[],[],[],[],[],[]],V::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[evenKey i,[],[],[],[],[],[],[],U],r,rfl,fun _ => rfl⟩⟩
    (m) (g) (hm)
  have h1 := write d [g,evenKey i,[],[],[],[],[]] ([]) ([]::m::m::r) false
  have h2 := write d [g,evenKey i,[],[],[],[],[]] ((false::[])) ([]::m::m::r) true
  exact h0.next (h1.next (h2))

def buildCount := seed ;; each 10 twice
def entry (g : Bits) (i j : Nat) (r : Bank) :=
  station g i [] [] ++ ([]::[]::markers j [false]::[]::r)

theorem countOk {d j : Nat} (g : Bits) (i : Nat) (r : Bank)
    (h : 2^j ≤ d) (l : j+1 ≤ d) :
    Good d buildCount (entry g i j r)
      (readyLeaf g i (2^j) ++ (markers j [false]::[]::r)) := by
  let m := markers j [false]
  have hm : m.length ≤ d := Nat.le_trans (Nat.le_of_eq (markersLen _ _)) l
  exact (seedOk g i m r hm).next
    (Forge.Walk.exit (readyLeaf g i (2^j) ++ [m]) [] r
      (powerWalk g m i j h [false] r) (Nat.le_of_succ_le l))
#print axioms seedOk
#print axioms countOk
end SatReview.Gen.Hist.VM.Canopy
