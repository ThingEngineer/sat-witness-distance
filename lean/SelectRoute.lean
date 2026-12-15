import SelectFork
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
theorem enter (D V : Listing) (h : Head) (r : Bank) (v : Bool) :
    Route (splitCode D V) ⟨0,result h v r⟩ 1
      ⟨if v then votePC D else 1,start h r⟩ := by
  have t := pull4 (show At (splitCode D V) 0 (.take 4 1 1 (votePC D)) from rfl)
    h.x h.y h.tape h.level (finalBit v) ([]::[]::[]::[]::[]::[]::r)
  cases v <;> exact t

theorem directRun (D V : Listing) (h : Head) (r : Bank) (k j t : Nat) (v : Reply)
    (a : Route D ⟨0,start h r⟩ t (trialReturn D k j h.x v)) :
    Route (splitCode D V) ⟨0,result h false r⟩ (1+t+1) (trialReturn (splitCode D V) k j h.x v) :=
  ((enter D V h r false).join (shiftRoute (splitParts D V).left a)).join
    (directReturn D V k j h.x v)

theorem votingRun (D V : Listing) (h : Head) (r : Bank) (k j t : Nat) (v : Reply)
    (a : Route V ⟨0,start h r⟩ t (trialReturn V k j h.x v)) :
    Route (splitCode D V) ⟨0,result h true r⟩ (1+t) (trialReturn (splitCode D V) k j h.x v) := by
  have b := shiftRoute (splitParts D V).right.right.right a
  rw [voteReturn] at b
  exact (enter D V h r true).join b

theorem follow {P C : Listing} {x y : Bank} {j k t u : Nat} {v : Reply} {w : Bits}
    (a : Runs P x t y) (b : Route C ⟨0,y⟩ u (trialReturn C k j w v)) :
    Route (connect P C) ⟨0,x⟩ (t+u) (trialReturn (connect P C) k j w v) := by
  have z := placed (connect P C)
  unfold connect at z
  have p := placedParts z
  have r := p.right
  rw [mapLen,Nat.zero_add] at r
  have c := shiftRoute (P:=connect P C) (p:=P.length) r b
  rw [packetExit] at c
  have e := a.atPC (P:=P) (U:=connect P C) (p:=0) p.left
  rw [Nat.zero_add] at e
  exact e.join c
#print axioms enter
#print axioms directRun
#print axioms votingRun
#print axioms follow
end SatReview.Gen.Hist.VM.Selector
