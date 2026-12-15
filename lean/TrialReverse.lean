import TrialTurn
namespace SatReview.Gen.Hist.VM.Trial
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start
def staging (g i c z o t xs u ys v : Bits) : Bank :=
  [g,i,c,[],z,o,[],[],[],[],t,xs,u,ys,v]

theorem restReady {d : Nat} {x : Wire} {xs : Bus} (h : Ready d (x::xs)) :
    Ready d xs := fun y e => h y (List.Mem.tail _ e)

theorem turns {d : Nat} (xs ys : Bus) (hx : Ready d xs) (hy : Ready d ys)
    (l : xs.length = ys.length) (g i c z o t tailBits : Bits) (r : Bank) (us vs : Bus) :
    Forge.Walk d 15 turn xs.length
      (staging g i c z o t (pack xs []) (pack us []) (pack ys []) (pack vs []) ++
        (markers xs.length (false::tailBits)::r))
      (staging g i c z o t [] (pack (List.reverseAux xs us) [])
        [] (pack (List.reverseAux ys vs) []) ++ ((false::tailBits)::r)) := by
  induction xs generalizing ys us vs with
  | nil =>
    cases ys with
    | nil => exact Forge.Walk.nil _ _ _ _
    | cons _ _ => cases l
  | cons x xs ih =>
    cases ys with
    | nil => cases l
    | cons y ys =>
      let m := markers xs.length (false::tailBits)
      have b := turnOk x y g i c z o t (pack xs []) (pack us []) (pack ys []) (pack vs [])
        (m::r) (hx x (List.Mem.head _)).right (hy y (List.Mem.head _)).right
      have a := once (staging g i c z o t (pack (x::xs) []) (pack us [])
        (pack (y::ys) []) (pack vs [])) m r b
      have result := a.append (ih ys (restReady hx) (restReady hy) (Nat.succ.inj l) (x::us) (y::vs))
      rw [Nat.add_comm 1] at result
      exact result
#print axioms restReady
#print axioms turns
end SatReview.Gen.Hist.VM.Trial
