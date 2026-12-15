import StartTick
namespace SatReview.Gen.Hist.VM.Start
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit
-- First tick consumes the anchor. The middle loop visits ordinary input wires.
def prime := tick ;; put 3 true ;; put 3 true
def middle := tick ;; advance 3 ;; put 11 true

def headCells (e v j : Nat) (g : Bits) (x : Wire) : Bank :=
  [tape (adder e v j) g,valKey (freshAt e j),valKey (cID e j),digitsOf x,
    valKey (e+1),valKey (e+2),[],[],[],[],remaining v j]

def during (e v j : Nat) (g s u m : Bits) (r : Bank) :=
  rowState e v (j+1) g (plain (j+1)) (unary (j+1) s::u::m::r)

theorem firstOk {d e : Nat} (h : ceiling e ≤ d) (g s u m : Bits) (v : Nat) (r : Bank) :
    Good d prime (rowState e v 0 g R (unary 1 s::u::m::r)) (during e v 0 g s u m r) := by
  let a := unary 1 s::u::m::r
  let w := [tape (adder e v 1) g,valKey (freshAt e 1),valKey (cID e 1)]
  let t := valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::remaining v 1::a
  exact (tickOk h v 0 (Nat.zero_lt_succ _) g a).next
    ((write d w [] t true).next (write d w [true] t true))

theorem middleOk {d e j : Nat} (h : ceiling e ≤ d) (l : j < e)
    (g s u m : Bits) (v : Nat) (r : Bank) :
    Forge.Walk d 13 middle 1 (during e v j g s u (true::m) r)
      (during e v (j+1) g s u m r) := by
  let a := unary (j+1) s::u::m::r
  have le : j+1 < widthOf e := Nat.lt_of_lt_of_le (Nat.succ_lt_succ l) (Nat.le_add_right _ 2)
  have p := tickOk h v (j+1) le g a
  rw [middleRank l] at p
  let w := [tape (adder e v (j+2)) g,valKey (freshAt e (j+2)),valKey (cID e (j+2))]
  let t := valKey (e+1)::valKey (e+2)::[]::[]::[]::[]::remaining v (j+2)::a
  have k := Nat.le_trans (kMono (Nat.succ_le_succ l)) (earlier (earlier (baseRoom h)))
  have b := advanceOk k w t
  have c := write d (headCells e v (j+2) g (plain (j+2))) (unary (j+1) s) (u::m::r) true
  exact Forge.once (headCells e v (j+1) g (plain (j+1)) ++ [unary (j+1) s,u]) m r
    (p.next (b.next c))
#print axioms firstOk
#print axioms middleOk
end SatReview.Gen.Hist.VM.Start
