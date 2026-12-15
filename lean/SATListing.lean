import RPSubset
namespace SatReview.Gen.Hist.VM
open Names
-- Five virtual stacks. Input after unpacking: [assignment,formula,[],[],[]].
-- pc 11 checks the declaration, 19 scans clauses, 24 scans literals,
-- 28 looks up the variable, 37 sets a hit, 39 restores the assignment.
def satCode : Listing := unpackCode 11 ++ [
  .halt false,  -- 9
  .halt true,  -- 10
  .take 1 9 12 13,  -- 11
  .take 0 16 9 9,  -- 12
  .take 0 9 14 15,  -- 13
  .put 2 false 11,  -- 14
  .put 2 true 11,  -- 15
  .take 2 19 17 18,  -- 16
  .put 0 false 16,  -- 17
  .put 0 true 16,  -- 18
  .take 1 9 20 21,  -- 19
  .take 1 10 9 9,  -- 20
  .put 4 false 22,  -- 21
  .put 4 false 23,  -- 22
  .put 4 false 24,  -- 23
  .take 1 9 25 27,  -- 24
  .take 3 9 26 26,  -- 25
  .take 4 19 26 26,  -- 26
  .take 4 9 28 28,  -- 27
  .take 1 9 29 34,  -- 28
  .take 0 9 30 31,  -- 29
  .put 0 false 32,  -- 30
  .put 0 true 33,  -- 31
  .take 1 9 37 39,  -- 32
  .take 1 9 39 37,  -- 33
  .take 0 9 35 36,  -- 34
  .put 2 false 28,  -- 35
  .put 2 true 28,  -- 36
  .take 3 38 38 38,  -- 37
  .put 3 true 39,  -- 38
  .take 2 24 40 41,  -- 39
  .put 0 false 39,  -- 40
  .put 0 true 39]  -- 41

theorem pc9 : At satCode 9 (.halt false) := rfl
theorem pc10 : At satCode 10 (.halt true) := rfl
theorem pc11 : At satCode 11 (.take 1 9 12 13) := rfl
theorem pc12 : At satCode 12 (.take 0 16 9 9) := rfl
theorem pc13 : At satCode 13 (.take 0 9 14 15) := rfl
theorem pc14 : At satCode 14 (.put 2 false 11) := rfl
theorem pc15 : At satCode 15 (.put 2 true 11) := rfl
theorem pc16 : At satCode 16 (.take 2 19 17 18) := rfl
theorem pc17 : At satCode 17 (.put 0 false 16) := rfl
theorem pc18 : At satCode 18 (.put 0 true 16) := rfl
theorem pc19 : At satCode 19 (.take 1 9 20 21) := rfl
theorem pc20 : At satCode 20 (.take 1 10 9 9) := rfl
theorem pc21 : At satCode 21 (.put 4 false 22) := rfl
theorem pc22 : At satCode 22 (.put 4 false 23) := rfl
theorem pc23 : At satCode 23 (.put 4 false 24) := rfl
theorem pc24 : At satCode 24 (.take 1 9 25 27) := rfl
theorem pc25 : At satCode 25 (.take 3 9 26 26) := rfl
theorem pc26 : At satCode 26 (.take 4 19 26 26) := rfl
theorem pc27 : At satCode 27 (.take 4 9 28 28) := rfl
theorem pc28 : At satCode 28 (.take 1 9 29 34) := rfl
theorem pc29 : At satCode 29 (.take 0 9 30 31) := rfl
theorem pc30 : At satCode 30 (.put 0 false 32) := rfl
theorem pc31 : At satCode 31 (.put 0 true 33) := rfl
theorem pc32 : At satCode 32 (.take 1 9 37 39) := rfl
theorem pc33 : At satCode 33 (.take 1 9 39 37) := rfl
theorem pc34 : At satCode 34 (.take 0 9 35 36) := rfl
theorem pc35 : At satCode 35 (.put 2 false 28) := rfl
theorem pc36 : At satCode 36 (.put 2 true 28) := rfl
theorem pc37 : At satCode 37 (.take 3 38 38 38) := rfl
theorem pc38 : At satCode 38 (.put 3 true 39) := rfl
theorem pc39 : At satCode 39 (.take 2 24 40 41) := rfl
theorem pc40 : At satCode 40 (.put 0 false 39) := rfl
theorem pc41 : At satCode 41 (.put 0 true 39) := rfl

variable {p j e z o : Nat} {v : Bool}
theorem take3 (h : At satCode p (.take 3 e z o)) (w x y a c : Bits) :
    Route satCode ⟨p,[w,x,y,a,c]⟩ 1 ⟨popNext a e z o,[w,x,y,a.drop 1,c]⟩ :=
  Route.one (Step.take [w,x,y] a [c] h)
theorem put3 (h : At satCode p (.put 3 v j)) (w x y a c : Bits) :
    Route satCode ⟨p,[w,x,y,a,c]⟩ 1 ⟨j,[w,x,y,v::a,c]⟩ :=
  Route.one (Step.put [w,x,y] a [c] h)
theorem take4 (h : At satCode p (.take 4 e z o)) (w x y a c : Bits) :
    Route satCode ⟨p,[w,x,y,a,c]⟩ 1 ⟨popNext c e z o,[w,x,y,a,c.drop 1]⟩ :=
  Route.one (Step.take [w,x,y,a] c [] h)
theorem put4 (h : At satCode p (.put 4 v j)) (w x y a c : Bits) :
    Route satCode ⟨p,[w,x,y,a,c]⟩ 1 ⟨j,[w,x,y,a,v::c]⟩ :=
  Route.one (Step.put [w,x,y,a] c [] h)
#print axioms pc9
#print axioms pc10
#print axioms pc11
#print axioms pc12
#print axioms pc13
#print axioms pc14
#print axioms pc15
#print axioms pc16
#print axioms pc17
#print axioms pc18
#print axioms pc19
#print axioms pc20
#print axioms pc21
#print axioms pc22
#print axioms pc23
#print axioms pc24
#print axioms pc25
#print axioms pc26
#print axioms pc27
#print axioms pc28
#print axioms pc29
#print axioms pc30
#print axioms pc31
#print axioms pc32
#print axioms pc33
#print axioms pc34
#print axioms pc35
#print axioms pc36
#print axioms pc37
#print axioms pc38
#print axioms pc39
#print axioms pc40
#print axioms pc41
#print axioms take3
#print axioms put3
#print axioms take4
#print axioms put4
end SatReview.Gen.Hist.VM
