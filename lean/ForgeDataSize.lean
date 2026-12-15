import ForgeRange
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
theorem signsSize (rs : Rows) : (signs rs).length = 4*rs.length+1 := by
  induction rs with
  | nil => rfl
  | cons c cs ih =>
    rw [signs,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih,
      List.length_cons,Nat.mul_succ]

theorem keySize {n : Nat} (es : List (Entry n)) (v : Nat) (h : keysFit es v) :
    (keyData es).length ≤ (2*v+2)*es.length+1 := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have u := Nat.le_trans (binSize (key x.fst)) (Nat.le_of_lt (h x (List.Mem.head _)))
    have a := Nat.succ_le_succ (Nat.mul_le_mul_left 2 u)
    have b := ih (fun y e => h y (List.Mem.tail _ e))
    rw [keyData,token,List.length_cons,packetWord,frameLength,revLen,List.length_nil,
      Nat.add_zero,List.length_cons,Nat.mul_succ,Nat.add_comm _ (2*v+2),Nat.add_assoc (2*v+2)]
    have e := Nat.succ_le_succ (Nat.add_le_add a b)
    rw [← Nat.succ_add (Nat.succ (2*v))] at e
    exact e

def keyLimit (n : Nat) := 2*(1+n)
def dataLimit (n : Nat) := (2*keyLimit n+2)*n+1
theorem ownerSize (x : Input) : (ownerBits (owners x)).length ≤ dataLimit (owners x).length := by
  have h : keysFit (entries (owners x)) (keyLimit (owners x).length) :=
    fun a t => Nat.lt_of_lt_of_le (inRoom _ a t) (keyRange x)
  have k := keySize _ _ h
  rw [entryCount,keysAreOwners] at k
  exact k
#print axioms signsSize
#print axioms keySize
#print axioms ownerSize
end SatReview.Gen.Hist.VM.Forge
