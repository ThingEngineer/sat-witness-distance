import SignalSpec
namespace SatReview.Gen.Hist.VM.Signal
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def body := writePair ;; spill 1 3 ;; bump ;; Start.advance 2
def desk (g : Bits) (i j : Nat) (v s : Bits) (r : Bank) :=
  g::digit i::valKey j::v::s::r
theorem bodyOk {d i j : Nat} (g v s : Bits) (r : Bank)
    (p : 2*(i+1) ≤ d) (q : K (j+1) ≤ d) :
    Good d body (desk g i j v s r)
      (desk (tape (pair i j) g) (i+1) (j+1) (packetWord (digit i) v) s r) := by
  have hp : (digit i).length ≤ d :=
    Nat.le_trans (binSize _) (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_succ _)) p)
  have hq : (valKey j).length ≤ d := by
    rw [nextKey] at q
    exact Nat.le_trans (binSize _) (Nat.le_trans (Nat.le_add_right _ 2) q)
  let z := tape (pair i j) g
  have a := writeOk g (v::s::r) hp hq
  have b := saveAt (i:=1) (j:=3) (F:=fun U V => z::U::valKey j::V::s::r)
    ⟨fun V => ⟨[z],valKey j::V::s::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[z,U,valKey j],s::r,rfl,fun _ => rfl⟩⟩ (digit i) v hp
  let t := packetWord (digit i) v::s::r
  exact a.next (b.next ((bumpOk p z (valKey j::t)).next (advanceOk q [z,digit (i+1)] t)))

def state (e i k : Nat) (g s : Bits) (r : Bank) :=
  desk (produced e i k g) (i+k) (k+1) (data (signals e i k)) s r
theorem lap {d e i k : Nat} (g s : Bits) (r : Bank) (l : k < e)
    (p : 2*(i+k+1) ≤ d) (q : K (k+1+1) ≤ d) :
    Forge.Walk d 4 body 1 (state e i k g (true::s) r) (state e i (k+1) g s r) := by
  rw [state,state,extend i g l,outputStep]
  exact once [produced e i k g,digit (i+k),valKey (k+1),data (signals e i k)] s r
    (bodyOk _ _ s r p q)
#print axioms bodyOk
#print axioms lap
end SatReview.Gen.Hist.VM.Signal
