import EncloseTransducer
namespace SatReview.Gen.Hist.VM.Enclose
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def deposit (i j : Nat) : Listing :=
  [.put j false 1,.take i 5 2 3,.put j false 4,.put j true 4,.put j true 1]
variable {i j : Nat} {F : Bits → Bits → Bank}
theorem storeLoop (h : PairAt i j F) (a b t : Bits) :
    Route (deposit i j) ⟨1,F a (frame t b)⟩ (3*a.length+1)
      ⟨5,F [] (frame (rev a t) b)⟩ := by
  let P := deposit i j
  induction a generalizing t with
  | nil => exact popPort (show At P 1 (.take i 5 2 3) from rfl) (h.left _) []
  | cons v a ih =>
    have k := popPort (show At P 1 (.take i 5 2 3) from rfl) (h.left (frame t b)) (v::a)
    have l := putPort (show At P 4 (.put j true 1) from rfl) (h.right a) (v::frame t b)
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*a.length),Nat.add_assoc]
    cases v with
    | false => exact ((k.join (putPort (show At P 2 (.put j false 4) from rfl)
        (h.right a) (frame t b))).join l).join (ih (false::t))
    | true => exact ((k.join (putPort (show At P 3 (.put j true 4) from rfl)
        (h.right a) (frame t b))).join l).join (ih (true::t))
def store (i j : Nat) : Piece := ⟨deposit i j,(lin 3 2).clock⟩
theorem storeOk (h : PairAt i j F) (a b : Bits) (u : a ∈ F a b) :
    Active.RunsOn (store i j) (F a b) (F [] (packetWord a b)) := by
  have z := (putPort (show At (deposit i j) 0 (.put j false 1) from rfl)
    (h.right a) b).join (storeLoop h a b [])
  rw [Nat.add_comm 1] at z
  exact z.weaken (Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (Bypass.component u)) 2) ((lin 3 2).covers _))
#print axioms storeLoop
#print axioms storeOk
end SatReview.Gen.Hist.VM.Enclose
