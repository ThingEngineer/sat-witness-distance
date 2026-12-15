import ForgeInspect
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
variable {n d : Nat}
def keyData : List (Entry n) → Bits
  | [] => [false]
  | x::xs => token (binary (key x.fst)) (keyData xs)
def keyTemp : List (Entry n) → Bits → Bits
  | [],u => u
  | x::xs,u => keyTemp xs (token (binary (key x.fst)) u)

theorem sweep (l : n ≤ d) (es : List (Entry n)) (i j : Nat) (o : inOrder es i)
    (h : keysFit es d) (v : j ≤ d) (acc : Group n) (u t m : Bits) (r : Bank) :
    Walk d 11 inspectKey es.length
      (gatherBank i acc u t m (keyData es) j r)
      (gatherBank (es.length+i) (selectKey j es acc) (keyTemp es u) t m [false] j r) := by
  induction es generalizing i acc u with
  | nil => rw [List.length_nil,Nat.zero_add]; exact Walk.nil _ _ _ _
  | cons a es ih =>
    have p := inspectOne l a i j o.left (h a (List.Mem.head _)) v acc u t m (keyData es) r
    have q := ih (i+1) o.right (fun x z => h x (List.Mem.tail _ z))
      (if key a.fst = j then a.snd::acc else acc) (token (binary (key a.fst)) u)
    have e := p.append q
    rw [Nat.succ_add,Nat.zero_add] at e
    rw [List.length_cons,Nat.succ_add,← Nat.add_succ]
    exact e

theorem sizeSelected (j : Nat) (es : List (Entry n)) (acc : Group n) :
    (selectKey j es acc).length ≤ es.length+acc.length := by
  induction es generalizing acc with
  | nil => rw [List.length_nil,Nat.zero_add]; exact Nat.le_refl _
  | cons a es ih =>
    rw [selectKey,List.length_cons,Nat.succ_add]
    cases decEq (key a.fst) j with
    | isTrue h => rw [if_pos h]; exact ih _
    | isFalse h => rw [if_neg h]; exact Nat.le_trans (ih acc) (Nat.le_succ _)
#print axioms sweep
#print axioms sizeSelected
end SatReview.Gen.Hist.VM.Forge
