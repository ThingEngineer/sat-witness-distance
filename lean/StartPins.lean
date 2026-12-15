import StartConstants
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
def pinCode := simple 4 true false ;; simple 5 true true ;; put 11 false ;; put 11 true

theorem pinsOk {d e : Nat} (hn : K (e+3) ≤ d) (g b s : Bits) (r : Bank) :
    Good d pinCode (g::valKey (e+3)::valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r)
      (pushGate (.pin (plain (e+2))) (pushGate (.pin (neg (plain (e+1)))) g)::valKey (e+3)::valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::unary 1 s::r) := by
  have hz := keyShort (earlier (earlier hn))
  have ho := keyShort (earlier hn)
  let a := pushGate (.pin (neg (plain (e+1)))) g
  let t := pushGate (.pin (plain (e+2))) a
  have h0 := simpleOk (i:=4) (r:=valKey (e+3)::valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r) (neg (plain (e+1))) (g) true
    ⟨[valKey (e+3),valKey (e+2),[]],valKey (e+2)::[]::[]::[]::[]::b::s::r,rfl,rfl⟩ (hz)
  have h1 := simpleOk (i:=5) (r:=valKey (e+3)::valKey (e+2)::[]::valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::b::s::r) (plain (e+2)) (a) true
    ⟨[valKey (e+3),valKey (e+2),[],valKey (e+1)],[]::[]::[]::[]::b::s::r,rfl,rfl⟩ (ho)
  have h2 := write d [t,valKey (e+3),valKey (e+2),[],valKey (e+1),valKey (e+2),[],[],[],[],b] (s) (r) false
  have h3 := write d [t,valKey (e+3),valKey (e+2),[],valKey (e+1),valKey (e+2),[],[],[],[],b] ((false::s)) (r) true
  exact h0.next (h1.next (h2.next (h3)))

def preset := constCode ;; pinCode

theorem presetOk {d e : Nat} (h : ceiling e ≤ d) (g s u : Bits) (v : Nat) (r : Bank) :
    Good d preset (building e g (Forge.binary v) s u r)
      (rowState e v 0 (tape (labels e ++ pinsAt e) g) R
        (unary 1 s::u::markers e [false]::backwards e::r)) := by
  have p := baseRoom h
  let tail := u::markers e [false]::backwards e::r
  rw [tapeJoin]
  exact (constOk p (tape (labels e) g) (Forge.binary v) s tail).next (pinsOk p _ _ _ _)
#print axioms pinsOk
#print axioms presetOk
end SatReview.Gen.Hist.VM.Start
