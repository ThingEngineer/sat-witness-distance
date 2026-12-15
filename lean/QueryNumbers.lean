import QueryNative
namespace SatReview.Gen.Hist.VM.Query
open Names Iso Aff Selector Schedule
-- Keep large ranks and quotients in binary, low bit first after decoding.
def putNumber (a : Nat) (z : Bits) := frame (rev (digits a a) []) z
def numberAt (b : Bits) : Nat × Bits :=
  let p := unframe b []
  (Selector.val p.fst,p.snd)
def getNumber (b : Bits) := some (numberAt b)

theorem numberRead (a : Nat) (z : Bits) : numberAt (putNumber a z) = (a,z) := by
  rw [putNumber,numberAt,unframeLaw,undo]
  dsimp only
  rw [digitsVal (Nat.le_refl _)]

theorem numberLen (a : Nat) (z : Bits) :
    (putNumber a z).length = 2*(digits a a).length+1+z.length := by
  rw [putNumber,frameLength,revLen,List.length_nil,Nat.add_zero (digits a a).length]

theorem numberMonotone (a : Nat) (z : Bits) : z.length ≤ (putNumber a z).length := by
  rw [numberLen]
  exact Nat.le_add_left _ _

def putMap (u : MapData) (z : Bits) := putNumber u.q (putList putNumber u.kept z)
def getMap (b : Bits) : Option (MapData × Bits) :=
  let p := numberAt b
  match scanList getNumber p.snd.length p.snd with
  | some (ks,z) => some (⟨p.fst,ks⟩,z)
  | none => none

theorem mapRead (u : MapData) (z : Bits) : getMap (putMap u z) = some (u,z) := by
  have l := listMinimum putNumber numberMonotone u.kept z
  have a := Nat.le_trans (Nat.le_trans (Nat.le_succ u.kept.length) (Nat.le_add_right _ _)) l
  have e := scanListPut getNumber putNumber u.kept _ z a
    (fun x _ t => congrArg some (numberRead x t))
  rw [getMap,putMap,numberRead]
  dsimp only
  rw [e]
#print axioms numberRead
#print axioms numberLen
#print axioms numberMonotone
#print axioms mapRead
end SatReview.Gen.Hist.VM.Query
