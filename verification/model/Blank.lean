import StandardTheorems
open SatReview SatReview.Gen.Hist.VM SatReview.Gen.Hist.VM.TapeTM
namespace Blanks

-- Compare tapes by all scanned symbols, independent of how many cells
-- have been allocated. Side zero starts at the head. Side one starts at -1.
def atPos : Cells → Nat → Symbol
  | [],_ => none
  | v::_,0 => v
  | _::t,i+1 => atPos t i
def same (u v : Cells) := ∀ i, atPos u i = atPos v i
def twin (x y : Tape) := same x.here y.here ∧ same x.past y.past
def equiv (x y : Snapshot) := x.pc = y.pc ∧ twin x.a y.a ∧ twin x.b y.b

theorem head (u : Cells) : scan u = atPos u 0 := by cases u <;> rfl
theorem tail (u : Cells) (i : Nat) : atPos (rest u) i = atPos u (i+1) := by cases u <;> rfl

theorem heads {u v : Cells} (h : same u v) : scan u = scan v := by
  rw [head,head]; exact h 0
theorem tails {u v : Cells} (h : same u v) : same (rest u) (rest v) := by
  intro i
  rw [tail,tail]; exact h _
theorem cons {u v : Cells} (h : same u v) (c : Symbol) : same (c::u) (c::v) := by
  intro i
  cases i with
  | zero => rfl
  | succ i => exact h i

theorem out {u v : Cells} (h : same u v) : readout u = readout v := by
  induction u generalizing v with
  | nil =>
    have e := heads h
    cases v with
    | nil => rfl
    | cons a v =>
      have f : none = a := e
      rw [← f]; rfl
  | cons a u ih =>
    have e := heads h
    cases v with
    | nil =>
      have f : a = none := e
      rw [f]; rfl
    | cons b v =>
      have f : a = b := e
      have t : same u v := tails h
      rw [← f]
      cases a with
      | none => rfl
      | some z => exact congrArg (List.cons z) (ih t)

theorem motion {x y : Tape} (h : twin x y) (u : Edit) : twin (edit x u) (edit y u) := by
  cases u with
  | left =>
    exact ⟨by
      show same (scan x.past::x.here) (scan y.past::y.here)
      rw [heads h.right]; exact cons h.left _,tails h.right⟩
  | stay c => exact ⟨cons (tails h.left) _,h.right⟩
  | right c => exact ⟨tails h.left,cons h.right _⟩

theorem action {x y : Snapshot} (h : equiv x y) (d : Bool) (a : Action) :
    equiv (act d x a) (act d y a) := by
  cases d with
  | false => exact ⟨rfl,motion h.right.left _,h.right.right⟩
  | true => exact ⟨rfl,h.right.left,motion h.right.right _⟩
theorem advance {x y : Snapshot} (h : equiv x y) (v : Bool) (c : Cmd) :
    equiv (step x v c) (step y v c) := by
  cases c with
  | halt => exact h
  | toss => exact ⟨rfl,h.right⟩
  | inspect d e z o =>
    have eq : scan (if d then x.b else x.a).here = scan (if d then y.b else y.a).here := by
      cases d with
      | false => exact heads h.right.left.left
      | true => exact heads h.right.right.left
    dsimp only [step]
    rw [eq]
    exact action h _ _

theorem noBlankOracle (p : Table) (n : Nat) (b : Bits) {x y : Snapshot} (h : equiv x y) :
    compute p n x b = compute p n y b := by
  induction n generalizing b x y with
  | zero => rfl
  | succ n ih =>
    rw [compute,compute,h.left]
    cases p.get? y.pc with
    | none => rfl
    | some c =>
      cases c with
      | halt v => exact congrArg (Prod.mk v) (out h.right.left.left)
      | toss => exact ih _ (advance h _ _)
      | inspect => exact ih _ (advance h _ _)
#print axioms noBlankOracle
end Blanks
