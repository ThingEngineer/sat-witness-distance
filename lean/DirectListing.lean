import DirectEscape
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
-- Registers 0..4 are lent to satCode. Registers 5..8 save reversed
-- source, packet, tape and level. Register 9 holds the little-endian
-- candidate. Register 10 stays empty for both checker return jumps.
def front : Listing := [
  .take 0 3 1 2, -- 0 source
  .put 5 false 0, -- 1
  .put 5 true 0, -- 2
  .take 2 6 4 5, -- 3 tape
  .put 7 false 3, -- 4
  .put 7 true 3, -- 5
  .take 3 9 7 8, -- 6 level
  .put 8 false 6, -- 7
  .put 8 true 6, -- 8
  .take 1 16 10 11, -- 9 head
  .put 6 false 13, -- 10
  .put 6 true 12, -- 11
  .put 9 true 9, -- 12
  .take 1 16 14 15, -- 13 body
  .put 6 false 13, -- 14
  .put 6 true 13, -- 15
  .take 6 21 17 19, -- 16 packet
  .put 1 false 18, -- 17
  .put 2 false 16, -- 18
  .put 1 true 20, -- 19
  .put 2 true 16, -- 20
  .take 2 24 22 23, -- 21 repack
  .put 6 false 21, -- 22
  .put 6 true 21, -- 23
  .take 9 27 25 26, -- 24 rank
  .put 2 false 24, -- 25
  .put 2 true 24, -- 26
  .take 2 81 28 30, -- 27 rerank
  .put 0 false 29, -- 28
  .put 9 false 27, -- 29
  .put 0 true 31, -- 30
  .put 9 true 27, -- 31
  .take 0 33 32 32, -- 32 no
  .take 1 34 33 33, -- 33
  .take 2 35 34 34, -- 34
  .take 3 36 35 35, -- 35
  .take 4 42 36 36, -- 36
  .take 0 38 37 37, -- 37 yes
  .take 1 39 38 38, -- 38
  .take 2 40 39 39, -- 39
  .take 3 41 40 40, -- 40
  .take 4 58 41 41, -- 41
  .take 9 47 43 44, -- 42 borrow
  .put 0 true 42, -- 43
  .put 9 false 45, -- 44
  .take 0 16 46 46, -- 45 restore
  .put 9 true 45, -- 46
  .take 0 48 47 47, -- 47 under
  .take 6 49 48 48, -- 48 miss
  .take 5 52 50 51, -- 49 missX
  .put 0 false 49, -- 50
  .put 0 true 49, -- 51
  .take 7 55 53 54, -- 52 missB
  .put 2 false 52, -- 53
  .put 2 true 52, -- 54
  .take 8 112 56 57, -- 55 missJ
  .put 3 false 55, -- 56
  .put 3 true 55, -- 57
  .take 9 61 59 60, -- 58 award
  .put 2 false 58, -- 59
  .put 2 true 58, -- 60
  .take 2 64 62 63, -- 61 hitW
  .put 0 false 61, -- 62
  .put 0 true 61, -- 63
  .take 5 67 65 66, -- 64 hitX
  .put 1 false 64, -- 65
  .put 1 true 64, -- 66
  .take 6 68 67 67, -- 67 hitY
  .take 7 69 68 68, -- 68
  .take 8 113 69 69] -- 69

def bridge : Ins → Ins
  | .halt false => .take 10 32 32 32
  | .halt true => .take 10 37 37 37
  | op => relocate 70 op

def code := front ++ satCode.map bridge

theorem layout : code.length = 112 := rfl

theorem mapped {Q : Listing} {i : Nat} {op : Ins} (h : At Q i op) :
    At (Q.map bridge) i (bridge op) := by
  induction Q generalizing i with
  | nil => cases i <;> cases h
  | cons x xs ih =>
    cases i with
    | zero =>
      have e : some x = some op := h
      cases e
      rfl
    | succ j => exact ih h

theorem checkerAt {i : Nat} {op : Ins} (h : At satCode i op) :
    At code (70+i) (bridge op) :=
  (placedParts (a:=front) (b:=satCode.map bridge) (placed code)).right i _ (mapped h)
#print axioms layout
#print axioms mapped
#print axioms checkerAt
end SatReview.Gen.Hist.VM.Direct
