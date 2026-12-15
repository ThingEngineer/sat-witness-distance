import LeastPad
namespace SatReview.Gen.Hist.VM.Least
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def insert := eat 12 ;; fetch 12 2 ;; wipe 2 ;; shiftWord 14 2 ;; spill 2 12 ;; put 12 true ;; wipe 2
theorem insertOk {d : Nat} (z m w : Bits) (r : Bank) (p : z.length ≤ d) (q : w.length ≤ d) :
    Good d Least.insert ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(true::packetWord z m)::[]::w::r)
      ([]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::[]::(true::(packetWord (rev w []) m))::[]::[]::r) := by
  have h0 := dropBit d [[],[],[],[],[],[],[],[],[],[],[],[]] ((packetWord z m)) ([]::w::r) true
  have h1 := fetchAt (i:=12) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::w::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[]],[]::w::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::U::[]::w::r,rfl,fun _ => rfl⟩⟩ (z) (m) (p)
  have h2 := clearAt [[],[]] (z) ([]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::w::r) (p)
  have h3 := Forge.shiftAt (i:=14) (j:=2) (F:=fun U V => []::[]::V::[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::U::r)
    ⟨fun V => ⟨[[],[],V,[],[],[],[],[],[],[],[],[],m,[]],r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::m::[]::U::r,rfl,fun _ => rfl⟩⟩ w [] q
  have h4 := saveAt (i:=2) (j:=12) (F:=fun U V => []::[]::U::[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::r)
    ⟨fun V => ⟨[[],[]],[]::[]::[]::[]::[]::[]::[]::[]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,
     fun U => ⟨[[],[],U,[],[],[],[],[],[],[],[],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩ ((rev w [])) (m) (Triplet.revShort q)
  have h5 := write d [[],[],(rev w []),[],[],[],[],[],[],[],[],[]] ((packetWord (rev w []) m)) ([]::[]::r) true
  have h6 := clearAt [[],[]] ((rev w [])) ([]::[]::[]::[]::[]::[]::[]::[]::[]::(true::(packetWord (rev w []) m))::[]::[]::r) (Triplet.revShort q)
  exact h0.next (h1.next (h2.next (h3.next (h4.next (h5.next (h6))))))
theorem zeroWord (k : Nat) : rev (tally k) [] = Direct.word k 0 := by
  have h : Selector.val (tally k) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [tally,valCons,ih]; rfl
  have t := Direct.canonical (tally k)
  rw [tallyLen,h] at t
  rw [tallyRev,t]
#print axioms insertOk
#print axioms zeroWord
end SatReview.Gen.Hist.VM.Least
