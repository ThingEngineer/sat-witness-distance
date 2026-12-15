import Targets
namespace SatReview.Checks

def zeroBit : Fin 1 := ⟨0, Nat.zero_lt_succ 0⟩
def unaryPos : Lit 1 := ⟨zeroBit,true⟩
def unused : CNF 2 := [[⟨⟨0,Nat.zero_lt_succ 1⟩,true⟩]]
def empty : CNF 0 := []
def impossible : CNF 0 := [[]]
def emptyOne : CNF 1 := []
def three : Clause 3 := [⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩]
def fourth : Exponent := ⟨1,4,by decide,by decide⟩

theorem zeroSuccess : Close Half empty (fun _ => false) :=
  ⟨fun _ => false,rfl,Nat.le_refl 0⟩

theorem noSolution : ¬ Has impossible := by
  intro h
  cases h with
  | intro w hw => cases hw

theorem shortUnique : Unique [[unaryPos]] := by
  refine ⟨fun _ => true,rfl,?_⟩
  intro w hw i
  have h : (w zeroBit == true || false) && true = true := hw
  have eq : i = zeroBit := indexEq i zeroBit (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
  rw [eq]
  cases ht : w zeroBit with
  | true => rfl
  | false => rw [ht] at h; cases h

theorem unusedAmbiguous : Has unused ∧ ¬ Unique unused := by
  let x : Word 2 := fun _ => true
  let y : Word 2 := fun i => i.val == 0
  have hx : Sat unused x := rfl
  have hy : Sat unused y := rfl
  refine ⟨⟨x,hx⟩,?_⟩
  intro h
  cases h with
  | intro w hw =>
    let i : Fin 2 := ⟨1,by decide⟩
    have e : true = false := (hw.right x hx i).symm.trans (hw.right y hy i)
    cases e

theorem exactClause : Triple three := by
  unfold three
  exact ⟨_,_,_,rfl,(by intro h; cases h),(by intro h; cases h),(by intro h; cases h)⟩

theorem oddBoundary : Half 81 40 ∧ ¬Half 81 41 ∧ Beyond fourth 81 43 ∧
    ¬Beyond fourth 81 44 := by
  unfold Beyond Half
  exact ⟨by decide, by decide, Or.inr (by decide), by decide⟩

-- A real program using one fair coin and returning that bit on empty input.
def flip : Program := ⟨[.toss 1 2,.push false false 3,.push false true 3,.stop true],⟨3,0⟩⟩
def answer (t : Bits) : Word 1 := output flip [] t 1

theorem adaptiveWitness : Tally 1 (fun t => Close Half emptyOne (answer t)) 2 :=
  ⟨1,1, Or.inl ⟨⟨fun _ => false,rfl,Nat.zero_le 1⟩,rfl⟩,
    Or.inl ⟨⟨fun _ => true,rfl,Nat.zero_le 1⟩,rfl⟩,rfl⟩

theorem noFixedWitness (w : Word 1) :
    ¬ (Half 1 (ham (answer [false]) w) ∧ Half 1 (ham (answer [true]) w)) := by
  intro h
  have a : Half 1 (0 + bit (xor2 false (w zeroBit))) := h.left
  have b : Half 1 (0 + bit (xor2 true (w zeroBit))) := h.right
  cases e : w zeroBit with
  | false => rw [e] at b; exact Nat.not_succ_le_self 1 b
  | true => rw [e] at a; exact Nat.not_succ_le_self 1 a

theorem shortClock : run ⟨flip.code,⟨2,0⟩⟩ [] [true] = (false,[]) := rfl

#print axioms zeroSuccess
#print axioms noSolution
#print axioms shortUnique
#print axioms unusedAmbiguous
#print axioms exactClause
#print axioms oddBoundary
#print axioms adaptiveWitness
#print axioms noFixedWitness
#print axioms shortClock
end SatReview.Checks
