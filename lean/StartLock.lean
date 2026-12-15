import StartSweep
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def lock := simple 2 true false ;; wipe 2 ;; wipe 3 ;; wipe 10
def retained (e : Nat) (g : Bits) (r : Bank) :=
  g::valKey (lengthID e)::[]::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::[]::r

theorem lockOk {d e : Nat} (f c : Nat) (g b : Bits) (r : Bank)
    (hx : (valKey (e+1)).length ≤ d) (hc : (valKey c).length ≤ d)
    (hb : b.length ≤ d) : Good d lock
    (g::valKey f::valKey c::valKey (e+1)::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::r)
    (pushGate (.pin (neg (plain c))) g::valKey f::[]::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::[]::r) := by
  let u := pushGate (.pin (neg (plain c))) g
  have h0 := simpleOk (i:=2) (r:=valKey f::valKey c::valKey (e+1)::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::r) (neg (plain c)) (g) true
    ⟨[valKey f],valKey (e+1)::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::r,rfl,rfl⟩ (hc)
  have h1 := clearAt [u,valKey f] (valKey c) (valKey (e+1)::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::r) (hc)
  have h2 := clearAt [u,valKey f,[]] (valKey (e+1)) (valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::r) (hx)
  have h3 := clearAt [u,valKey f,[],[],valKey (e+1),valKey (e+2),[],[],[],[]] (b) (r) (hb)
  exact h0.next (h1.next (h2.next (h3)))

theorem lastOk {d e v : Nat} (h : ceiling e ≤ d) (l : (Forge.binary v).length ≤ d)
    (g : Bits) (r : Bank) :
    Good d lock (rowState e v (widthOf e) g (plain (e+1)) r)
      (retained e (pushGate (closing e) (tape (adder e v (widthOf e)) g)) r) := by
  have c := keyShort (carryRoom h (Nat.le_refl _))
  rw [closing,carryId]
  exact lockOk (lengthID e) (cID e (widthOf e)) _ _ r
    (keyShort (earlier (earlier (baseRoom h)))) c (Nat.le_trans (tailSize v _) l)

def comparison := runRank ;; pad ;; lock

theorem comparisonOk {d e v : Nat} (h : ceiling e ≤ d) (l : (Forge.binary v).length ≤ d)
    (g s u : Bits) (r : Bank) :
    Good d comparison (rowState e v 0 g R (unary 1 s::u::markers e [false]::r))
      (retained e (pushGate (closing e) (tape (adder e v (widthOf e)) g))
        (unary (e+1) s::u::[]::r)) :=
  (rankLoop h g s u v r).next ((padOk h g v _).next (lastOk h l _ _))
#print axioms lockOk
#print axioms lastOk
#print axioms comparisonOk
end SatReview.Gen.Hist.VM.Start
