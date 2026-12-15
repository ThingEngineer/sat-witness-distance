import SocketDevice
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def produced (p : Constants) (addr : Bus) (j i : Nat) (ys : List Nat) :=
  Emit.expand (lookupLog p j addr ys i).gates

theorem lookupLaw (p : Constants) (addr : Bus) (j i : Nat) (ys : List Nat)
    (pos : 0 < i) (w : wired p addr j i)
    (a : Env) (k : Nat) (l : k < 2^j) (h : encodesAt a p addr j k) :
    let z := Gen.lookup p j addr ys i
    (∃ b, preserve a b i ∧ valid b (produced p addr j i ys)) ∧
    (∀ b, preserve a b i → valid b (produced p addr j i ys) →
      z.value.length = j ∧ encodesAt b p z.value j (ys.getD k 0)) ∧
    (∀ b c, preserve b c i → valid b (produced p addr j i ys) →
      valid c (produced p addr j i ys) → preserve b c z.next) := by
  rw [produced,(lookupLog p j addr ys i).agrees]
  exact ⟨lookupExtend p addr j i k ys pos w a l h,
    fun b e hb => lookupResult p addr j i k ys pos b l (moveAddress p addr j i k a b w e h) hb,
    fun b c e hb hc => lookupUnique p addr j i ys pos w b c hb hc e⟩
#print axioms lookupLaw
end SatReview.Gen.Hist.VM.Socket
