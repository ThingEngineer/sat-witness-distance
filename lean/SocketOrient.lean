import SocketSplit
namespace SatReview.Gen.Hist.VM.Socket
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Grove SatReview.Gen.Hist.VM.Canopy SatReview.Gen.Hist.VM.Mask SatReview.Gen.Hist.VM.Roster
def orientCode := put 7 false ;; each 11 pullOut ;; each 15 pullIn ;; increment 1

def incoming (g : Bits) (i n : Nat) (xs ys : Signals) (t c v y w : Bits) :=
  rack g (evenKey i) [] [] [] t (ticks n)
    (Grove.stream ys.reverse (Grove.stream xs.reverse [])) c (ticks n) v y w

def ordered (g : Bits) (i n : Nat) (xs ys : Signals) (t c v y w : Bits) :=
  rack g (valKey i) (Grove.stream xs []) (Grove.stream ys []) (ticks n)
    t [] [] c [] v y w

theorem orientOk {i n d : Nat} (xs ys : Signals)
    (lx : xs.length = n) (ly : ys.length = n) (hx : small d xs) (hy : small d ys)
    (hi : K i ≤ d) (hn : n ≤ d) (g t c v y w : Bits) (r : Bank) :
    Good d orientCode (incoming g i n xs ys t c v y w ++ r)
      (ordered g i n xs ys t c v y w ++ r) := by
  let k := evenKey i
  let a := Grove.stream xs []
  let b := Grove.stream ys []
  let u := Grove.stream xs.reverse []
  let z := Grove.stream ys.reverse u
  have firstRun := outs ys.reverse (everyRev hy) g k [] [] [false] t [false] u
    c (ticks n) v y w r
  rw [reverseSize,ly,reversedTwice] at firstRun
  have secondRun := ins xs.reverse (everyRev hx) g k [] b (ticks n) t [] [] c [false] v y w r
  rw [reverseSize,lx,reversedTwice] at secondRun
  have p := write d [g,k,[],[],[],[],[]]
    [] ([]::[]::t::ticks n::[]::z::c::ticks n::v::[]::y::w::r) false
  have f := Forge.Walk.exit [g,k,[],[],[],[],b,ticks n,[],[],t] []
    ([]::u::c::ticks n::v::[]::y::w::r) firstRun hn
  have m := Forge.Walk.exit [g,k,[],[],[],a,b,ticks n,[],[],t,[],[],[],c]
    [] (v::[]::y::w::r) secondRun hn
  have last := incrementOk (Nat.le_of_succ_le hi) [g]
    ([]::[]::[]::a::b::ticks n::[]::[]::t::[]::[]::[]::c::[]::v::[]::y::w::r)
  exact p.next (f.next (m.next last))
#print axioms orientOk
end SatReview.Gen.Hist.VM.Socket
