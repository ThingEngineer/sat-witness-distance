import DirectClear
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
def bank (x y b j w : Bits) (r : Bank) :=
  []::[]::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) w r

def checkTime (s : Nat) := 16*s+7+1+(s+s+(16*s+7)+5)

theorem checkRun (x y b j w : Bits) (r : Bank) (l : w.length ≤ y.length) :
    Route code ⟨81,w::y::[]::[]::[]::saved (rev x []) (rev y []) (rev b []) (rev j []) w r⟩
      (checkTime y.length) ⟨leave (test y w),bank x y b j w r⟩ := by
  cases verdict y w with
  | intro p t =>
    cases t with
    | intro a t =>
      cases t with
      | intro f t =>
        cases t with
        | intro c t =>
          cases t with
          | intro d t =>
            cases t with
            | intro e z =>
              let u := saved (rev x []) (rev y []) (rev b []) (rev j []) w r
              have h := framedRoute u z.left
              have i := returnJump z.right a f c d e (rev x []) (rev y []) (rev b []) (rev j []) w r
              have q := (h.join i).join (clean (test y w) a f c d e u)
              have m : mass [a,f,c,d,e] ≤ w.length+y.length+allowance y 7 := routeMass z.left
              exact q.weaken (Nat.add_le_add_left
                (Nat.add_le_add_right (Nat.le_trans m
                  (Nat.add_le_add_right (Nat.add_le_add_right l _) _)) _) _)
#print axioms checkRun
end SatReview.Gen.Hist.VM.Direct
