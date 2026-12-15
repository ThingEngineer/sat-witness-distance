import TrialInsert
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def cellsLike (g i z o t xs u : Bits) : Bank :=
  [g,i,[],[],z,o,[],[],[],[],t,xs,u,[]]

theorem transfers {d : Nat} (xs : Bus) (hx : Ready d xs)
    (g i z o t m : Bits) (r : Bank) (us : Bus) :
    Forge.Walk d 14 Transfer xs.length
      (cellsLike g i z o t (pack xs []) (pack us []) ++ (markers xs.length (false::m)::r))
      (cellsLike g i z o t [] (pack (List.reverseAux xs us) []) ++ ((false::m)::r)) := by
  induction xs generalizing us with
  | nil => exact Forge.Walk.nil _ _ _ _
  | cons x xs ih =>
    let tailBits := markers xs.length (false::m)
    have b := TransferOk x g i z o t (pack xs []) (pack us []) tailBits r
      (hx x (List.Mem.head _)).right
    have a := once (cellsLike g i z o t (pack (x::xs) []) (pack us [])) tailBits r b
    have result := a.append (ih (restReady hx) (x::us))
    rw [Nat.add_comm 1] at result
    exact result

def cut := Discard ;; each 14 Transfer
theorem cutOk {d n : Nat} (xs : Bus) (hx : Ready d xs)
    (l : xs.length = n+1) (k : n ≤ d) (g i z o t m : Bits) (r : Bank) :
    Good d cut (cellsLike g i z o t (pack xs.reverse []) [] ++
      (markers n (false::m)::r))
      (cellsLike g i z o t [] (pack (xs.take n) []) ++ (m::r)) := by
  cases splitLast xs n l with
  | intro x eqn =>
    have hv := readyRev hx
    rw [eqn] at hv
    have a := DiscardOk x g i z o t (pack (xs.take n).reverse []) []
      (markers n (false::m)) r (hv x (List.Mem.head _)).right
    have u := transfers _ (restReady hv) g i z o t m r []
    have cutSizeEq : (xs.take n).reverse.length = n :=
      (revLength _ []).trans (takeSize xs n (Nat.le_of_succ_le (Nat.le_of_eq l.symm)))
    have cutBackEq : List.reverseAux (xs.take n).reverse [] = xs.take n := Job.sameBus _
    rw [cutSizeEq,cutBackEq] at u
    rw [eqn]
    exact a.next (Forge.Walk.exit (cellsLike g i z o t [] (pack (xs.take n) [])) m r u k)
#print axioms transfers
#print axioms cutOk
end SatReview.Gen.Hist.VM.Trial
