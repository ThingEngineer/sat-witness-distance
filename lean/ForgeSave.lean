import ForgeChannels
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def saveListing (i j : Nat) : Listing :=
  [.put j false 1, .take i 7 2 4, .put 1 false 3, .put j false 6,
    .put 1 true 5, .put j true 6, .put j true 1]
def packetWord (a b : Bits) := frame (rev a []) b
variable {i j : Nat} {F : Bits → Bits → Bank}

theorem writeLoop (h : PairAt i j F) (a b t s : Bits) :
    Route (saveListing (i+2) (j+2)) ⟨1,[]::s::F a (frame t b)⟩ (4*a.length+1)
      ⟨7,[]::rev a s::F [] (frame (rev a t) b)⟩ := by
  let P := saveListing (i+2) (j+2)
  induction a generalizing s t with
  | nil =>
    exact popPort (show At P 1 (.take (i+2) 7 2 4) from rfl)
      (shifted (h.left (frame t b)) [[],s]) []
  | cons v a ih =>
    have k := popPort (show At P 1 (.take (i+2) 7 2 4) from rfl)
      (shifted (h.left (frame t b)) [[],s]) (v::a)
    have p := shifted (h.right a) [[],v::s]
    have j1 := putPort (show At P 6 (.put (j+2) true 1) from rfl) p (v::frame t b)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (4*a.length),Nat.add_assoc]
    cases v with
    | false =>
      exact (((k.join (put1 (show At P 2 (.put 1 false 3) from rfl) [] s _)).join
        (putPort (show At P 3 (.put (j+2) false 6) from rfl) p (frame t b))).join j1).join (ih (false::t) (false::s))
    | true =>
      exact (((k.join (put1 (show At P 4 (.put 1 true 5) from rfl) [] s _)).join
        (putPort (show At P 5 (.put (j+2) true 6) from rfl) p (frame t b))).join j1).join (ih (true::t) (true::s))
#print axioms writeLoop
end SatReview.Gen.Hist.VM.Forge
