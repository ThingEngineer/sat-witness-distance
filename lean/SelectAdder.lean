import SelectWidth
namespace SatReview.Gen.Hist.VM.Selector
open Names Iso Aff
-- The first four registers are the driver's immutable context during arithmetic.
structure Head where
  x : Bits
  y : Bits
  tape : Bits
  level : Bits

def regs (h : Head) (a b u v : Bits) (r : Bank) : Bank :=
  h.x::h.y::h.tape::h.level::a::b::u::v::r

def addCode : Listing :=
  [.take 4 2 4 6, .take 4 3 5 7,
   .take 5 8 10 12, .take 5 9 11 13,
   .put 6 false 14, .put 6 false 15, .put 6 true 16, .put 6 true 17,
   .take 6 28 26 27, .put 7 true 8,
   .put 7 false 0, .put 7 true 0, .put 7 true 0, .put 7 false 1,
   .take 5 18 18 22, .take 5 19 19 23, .take 5 20 20 24, .take 5 21 21 25,
   .put 7 false 0, .put 7 true 0, .put 7 true 0, .put 7 false 1,
   .put 7 true 0, .put 7 false 1, .put 7 false 1, .put 7 true 1,
   .put 4 false 8, .put 4 true 8, .take 7 31 29 30, .put 5 false 28, .put 5 true 28]

variable (h : Head) (a b u v : Bits) (r : Bank)

theorem haltAdd (c : Bool) :
    Route addCode ⟨bit c,regs h [] [] u v r⟩ 3
      ⟨8,regs h [] [] u (rev (finalBit c) v) r⟩ := by
  cases c with
  | false =>
    have t := pull4 (show At addCode 0 (.take 4 2 4 6) from rfl) h.x h.y h.tape h.level [] ([]::u::v::r)
    exact (t.join (pull5 (show At addCode 2 (.take 5 8 10 12) from rfl) _ _ _ _ [] [] _)).weaken
      (by decide)
  | true =>
    have t := pull4 (show At addCode 1 (.take 4 3 5 7) from rfl) h.x h.y h.tape h.level [] ([]::u::v::r)
    have e := t.join (pull5 (show At addCode 3 (.take 5 9 11 13) from rfl) _ _ _ _ [] [] _)
    exact e.join (push7 (show At addCode 9 (.put 7 true 8) from rfl) _ _ _ _ _ _ _ _ _)

theorem addRight (y c : Bool) :
    Route addCode ⟨bit c,regs h [] (y::b) u v r⟩ 3
      ⟨bit (carry false y c),regs h [] b u (sumBit false y c::v) r⟩ := by
  have l : At addCode (bit c) (.take 4 (2+bit c) (4+bit c) (6+bit c)) := by cases c <;> rfl
  have e : At addCode (2+bit c) (.take 5 (8+bit c) (10+bit c) (12+bit c)) := by cases c <;> rfl
  have z : At addCode (popNext (y::b) (8+bit c) (10+bit c) (12+bit c))
      (.put 7 (sumBit false y c) (bit (carry false y c))) := by cases c <;> cases y <;> rfl
  have a0 := pull4 l h.x h.y h.tape h.level [] ((y::b)::u::v::r)
  exact (a0.join (pull5 e _ _ _ _ [] (y::b) _)).join (push7 z _ _ _ _ _ _ _ _ _)

theorem addLeft (x c : Bool) :
    Route addCode ⟨bit c,regs h (x::a) b u v r⟩ 4
      ⟨bit (carry x (b.getD 0 false) c),
        regs h a (b.drop 1) (x::u) (sumBit x (b.getD 0 false) c::v) r⟩ := by
  have l : At addCode (bit c) (.take 4 (2+bit c) (4+bit c) (6+bit c)) := by cases c <;> rfl
  have e : At addCode (popNext (x::a) (2+bit c) (4+bit c) (6+bit c))
      (.put 6 x (14+(2*bit x+bit c))) := by cases c <;> cases x <;> rfl
  have t : At addCode (14+(2*bit x+bit c)) (.take 5 (18+(2*bit x+bit c)) (18+(2*bit x+bit c)) (22+(2*bit x+bit c))) := by
    cases c <;> cases x <;> rfl
  have z : At addCode (popNext b (18+(2*bit x+bit c)) (18+(2*bit x+bit c)) (22+(2*bit x+bit c)))
      (.put 7 (sumBit x (b.getD 0 false) c) (bit (carry x (b.getD 0 false) c))) := by
    cases b with
    | nil => cases c <;> cases x <;> rfl
    | cons y b => cases c <;> cases x <;> cases y <;> rfl
  have a0 := pull4 l h.x h.y h.tape h.level (x::a) (b::u::v::r)
  have a1 := a0.join (push6 e _ _ _ _ a b u _)
  exact (a1.join (pull5 t _ _ _ _ a b _)).join (push7 z _ _ _ _ _ _ _ _ _)
#print axioms haltAdd
#print axioms addRight
#print axioms addLeft
end SatReview.Gen.Hist.VM.Selector
