import SelectParse
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
open Phase
def pc : Phase → Nat
  | head => 0
  | clause => 1
  | lit => 2
  | idx => 3
  | sign => 4
  | finished => 5

def entry (p : Phase) (v : Bool) := 6+2*pc p+bit v
def dest : Phase → Bool → Nat
  | head,true => 18
  | clause,true => 20
  | p,v => pc (next p v)

def scan : Listing :=
  [.take 1 21 6 7, .take 1 21 8 9, .take 1 21 10 11,
   .take 1 21 12 13, .take 1 21 14 15, .take 1 21 16 17,
   .put 4 false 1, .put 4 true 18, .put 4 false 5, .put 4 true 20,
   .put 4 false 1, .put 4 true 3, .put 4 false 4, .put 4 true 3,
   .put 4 false 2, .put 4 true 2, .put 4 false 5, .put 4 true 5,
   .put 8 false 19, .put 10 false 0, .put 8 false 2,
   .take 4 24 22 23, .put 1 false 21, .put 1 true 21]

def readBank (h : Head) (x y : Bits) (s n : Nat) (r : Bank) :=
  work ⟨h.x,x,h.tape,h.level⟩ y [] s 0 (tally n::r)

theorem readTag (p : Phase) :
    At scan (pc p) (.take 1 21 (entry p false) (entry p true)) := by
  cases p <;> rfl

theorem countStep (h : Head) (x y : Bits) (s n : Nat) (r : Bank) (p : Phase) (v : Bool) :
    Route scan ⟨dest p v,readBank h x y s n r⟩ 2
      ⟨pc (next p v),readBank h x y (s+(nv p v+nc p v)) (n+nv p v) r⟩ := by
  let u := [h.x,x,h.tape,h.level,y,[],[],[]]
  have a := Route.one (Step.put u (tally s) ([]::tally n::r)
    (show At scan 18 (.put 8 false 19) from rfl))
  have b := Route.one (Step.put [h.x,x,h.tape,h.level,y,[],[],[],tally (s+1),[]] (tally n) r
    (show At scan 19 (.put 10 false 0) from rfl))
  have c := Route.one (Step.put u (tally s) ([]::tally n::r)
    (show At scan 20 (.put 8 false 2) from rfl))
  cases p <;> cases v <;> first
    | exact (Route.stay _).weaken (Nat.zero_le _)
    | exact a.join b
    | exact c.weaken (by decide)

theorem scanOne (h : Head) (x y : Bits) (s n : Nat) (r : Bank) (p : Phase) (v : Bool) :
    Route scan ⟨pc p,readBank h (v::x) y s n r⟩ 4
      ⟨pc (next p v),readBank h x (v::y) (s+(nv p v+nc p v)) (n+nv p v) r⟩ := by
  have e : At scan (entry p v) (.put 4 v (dest p v)) := by cases p <;> cases v <;> rfl
  have a := take1 (readTag p) h.x (v::x)
    (h.tape::h.level::y::[]::[]::[]::tally s::[]::tally n::r)
  have b := push4 e h.x x h.tape h.level y ([]::[]::[]::tally s::[]::tally n::r)
  have c := countStep h x (v::y) s n r p v
  cases v <;> exact (a.join b).join c
#print axioms readTag
#print axioms countStep
#print axioms scanOne
end SatReview.Gen.Hist.VM.Selector
