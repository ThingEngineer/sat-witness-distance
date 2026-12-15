import RosterSend
namespace SatReview.Gen.Hist.VM.Roster
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask
def linkRegs (g i : Bits) (n : Nat) : Bank :=
  [g,i,[],Mask.table (down n),[],[],[],[]]
def keepRegs (t u v c h : Bits) (ys : List Nat) (r : Bank) :=
  []::t::u::[]::v::c::h::Mask.table ys::r

theorem sendSteps {d n : Nat} (l : n ≤ d) (g i t u v c h : Bits)
    (ys : List Nat) (r : Bank) :
    Forge.Walk d 8 Send n
      (linkRegs g i n ++ (markers n [false]::keepRegs t u v c h ys r))
      (linkRegs g i 0 ++ ([false]::keepRegs t u v c h (List.range.loop n ys) r)) := by
  induction n generalizing ys with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ n ih =>
    have b := Nat.le_of_succ_le l
    have a := once (linkRegs g i (n+1)) (markers n [false]) (keepRegs t u v c h ys r)
      (SendOk g i (markers n [false]) t u v c h n ys r b)
    have w := a.append (ih b (n::ys))
    rw [Nat.add_comm 1] at w
    exact w

def rangeCode := put 3 false ;; put 8 false ;; each 7 step ;; wipe 2 ;;
  put 16 false ;; each 8 Send ;; eat 3

def core (g i : Bits) : Bank := [g,i,[],[],[],[],[]]
def materials (t u v c h y : Bits) (r : Bank) :=
  []::t::u::[]::v::c::h::y::r

theorem rangeOk {d n : Nat} (l : n ≤ d) (g i t u v c h : Bits) (r : Bank) :
    Good d rangeCode
      (core g i ++ (markers n [false]::[]::materials t u v c h [] r))
      (core g i ++ ([]::[]::keepRegs t u v c h (List.range n) r)) := by
  let m := markers n [false]
  let rest := materials t u v c h [] r
  have a := write d [g,i,[]] [] ([]::[]::[]::m::[]::rest) false
  have b := write d (base g i 0 ++ [m]) [] rest false
  have p := Forge.Walk.exit (base g i n) [] (m::rest) (countSteps l g i [false] rest) l
  have c1 := clearAt [g,i] (Forge.binary n) (Mask.table (down n)::[]::[]::[]::[]::m::rest)
    (Nat.le_trans (binSize _) l)
  have c2 := write d (linkRegs g i n ++ [m,[],t,u,[],v,c,h]) [] r false
  have q := Forge.Walk.exit (linkRegs g i 0) [] (keepRegs t u v c h (List.range n) r)
    (sendSteps l g i t u v c h [] r) l
  have last := dropBit d [g,i,[]] [] ([]::[]::[]::[]::[]::keepRegs t u v c h (List.range n) r) false
  exact a.next (b.next (p.next (c1.next (c2.next (q.next last)))))
#print axioms sendSteps
#print axioms rangeOk
end SatReview.Gen.Hist.VM.Roster
