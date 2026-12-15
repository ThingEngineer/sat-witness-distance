import ReviseBack
namespace SatReview.Gen.Hist.VM.Revise
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def divide := put 5 false ;; each 3 move ;; put 2 false ;; each 5 back ;; eat 2
def initial (x : Bits) (w : Nat) (r : Bank) := x::[]::[]::Roster.ticks w::[]::[]::r
def divided (x y : Bits) (r : Bank) := x::y::[]::[]::[]::[]::r
theorem divideOk {d : Nat} (a b : Bits) (l : a.length ≤ d) (r : Bank) :
    Good d Revise.divide (initial (a++b) a.length r) (divided b (norm a) r) := by
  have z := Forge.write d [a++b,[],[],Roster.ticks a.length,[]] [] r false
  have f := Forge.Walk.exit [b,[],[]] [] (rev a []::Roster.ticks a.length::r)
    (forward d a b [] 0 r) l
  have g := Forge.write d [b,[]] [] ([]::rev a []::Roster.ticks a.length::r) false
  have h := Forge.Walk.exit [b,norm a,[live (norm a)],[],[]] [] r
    (backward d a b [] 0 r) l
  exact z.next (f.next (g.next (h.next (dropBit d [b,norm a] [] ([]::[]::[]::r) (live (norm a))))))
def divider : Piece := ⟨Revise.divide.code,Forge.price Revise.divide⟩
theorem quotient (w n : Nat) (h : 2^w ≤ n) (r : Bank) :
    Executes divider (initial (Forge.binary n) w r)
      (divided (Forge.binary (n/2^w)) (Forge.binary (n%2^w)) r) := by
  match splitAtWidth w n h with
  | ⟨a,e,l,t⟩ =>
    let q := Forge.binary (n/2^w)
    have p : Executes divider (initial (a++q) a.length r) (divided q (norm a) r) :=
      Flow.charge (divideOk a q (Character.marks (k:=a.length)
        (Flow.field (x:=initial (a++q) a.length r) (.tail _ (.tail _ (.tail _ (.head _)))))) r)
    rw [l,t] at p
    rw [e]
    exact p
#print axioms divideOk
#print axioms quotient
end SatReview.Gen.Hist.VM.Revise
