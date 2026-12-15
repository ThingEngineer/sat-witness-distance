import QueryCharge
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
def sendRows := loopBlock 2 send
variable {n : Nat}

theorem rowsRun (g : CNF n) (h : trueTriples g) (b y : Bits) (r : Bank) :
    ∃ w, Runs sendRows (raw (stream g) 0 g.length b y r) (3*(body g []).length)
      (raw [] 0 0 b w r) ∧ rev w [false] = rev y (body g []) := by
  induction g generalizing y with
  | nil =>
    exact ⟨y,(loopZero send [[],[]] (b::[]::[]::y::[]::r)).grow (by decide : 1 ≤ 3),rfl⟩
  | cons c g ih =>
    cases h c (List.Mem.head _) with
    | intro l h1 => cases h1 with
      | intro m h2 => cases h2 with
        | intro p h3 =>
          cases h3.left
          have t := tripleRun l m p 0 g.length b y (stream g) r
          cases ih (fun a z => h a (List.Mem.tail _ z)) (appendRow l m p y) with
          | intro w v =>
            have z := loopNext [stream ([l,m,p]::g),[]] (tally g.length)
              (b::[]::[]::y::[]::r) t ⟨_,_,_,_,_,_,_,_,rfl⟩ v.left
            refine ⟨w,z.grow ?_,v.right.trans (reverseRow l m p y (body g []))⟩
            simp only [body,putList,putLit,List.length_cons,unarySize]
            exact sumBound _ _ _ _
#print axioms rowsRun
end SatReview.Gen.Hist.VM.Query
