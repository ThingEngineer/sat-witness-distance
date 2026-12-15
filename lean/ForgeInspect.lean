import ForgeSelectKey
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def inspectKey := fetch 11 2 ;; two 2 12 ;; fork 0 capture ;; parkKey ;; increment 1
def gatherBank (i : Nat) (acc : Group n) (u t m e : Bits) (j : Nat) (r : Bank) :=
  table [] (binary i) [] (points acc) u t m e (binary j) r

theorem inspectOne (l : n ≤ d) (a : Entry n) (i j : Nat) (lo : a.snd.val = i)
    (h : key a.fst < d) (v : j ≤ d) (acc : Group n) (u t m e : Bits) (r : Bank) :
    Walk d 11 inspectKey 1
      (gatherBank i acc u t m (token (binary (key a.fst)) e) j r)
      (gatherBank (i+1) (if key a.fst = j then a.snd::acc else acc)
        (token (binary (key a.fst)) u) t m e j r) := by
  cases lo
  let I := point a.snd
  let b := binary (key a.fst)
  let G := points acc
  let J := binary j
  let z := points (if key a.fst = j then a.snd::acc else acc)
  have p := Nat.le_trans (binSize _) (Nat.le_trans (Nat.le_of_lt h) (Nat.le_refl d))
  have k := Nat.le_trans (Nat.le_of_lt a.snd.isLt) l
  have a1 := loadKey I b G u t m e J r p
  have a2 := compareKey I b G u t m e J r p (Nat.le_trans (binSize j) v)
  have a3 := tagPoint a j k acc u t m e r
  have a4 := parkKeyOk I b z u t m e J r p
  have a5 := incrementOk k [[]] ([]::[]::z::token b u::[]::[]::[]::t::m::e::J::r)
  exact once [[],I,[],[],G,u,[],[],[],t,m] (packetWord b e) (J::r)
    (a1.next (a2.next (a3.next (a4.next a5))))
#print axioms inspectOne
end SatReview.Gen.Hist.VM.Forge
