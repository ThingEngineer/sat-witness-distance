import IsolationRuntime
namespace SatReview.Gen.Hist.VM
open Names
-- Slots 0,1,2 simulate the tape, left and right stack. Slots 3 through 8
-- store unused random bits, call clock, samples remaining, framed results,
-- reversed packet and a temporary counter, respectively.
def batchEnd (ops : Code) := 27+2*ops.length
def batchPorts : Ports := ⟨19,fun _ => 20⟩

def batchCode (ops : Code) : Listing :=
  [Ins.take 5 (batchEnd ops) 1 1,  -- 0
   Ins.take 4 6 2 2,  -- 1
   Ins.put 8 false 3,  -- 2
   Ins.take 3 4 4 5,  -- 3
   Ins.put 2 false 1,  -- 4
   Ins.put 2 true 1,  -- 5
   Ins.take 2 9 7 8,  -- 6
   Ins.put 0 false 6,  -- 7
   Ins.put 0 true 6,  -- 8
   Ins.take 8 11 10 10,  -- 9
   Ins.put 4 false 9,  -- 10
   Ins.take 7 16 12 13,  -- 11
   Ins.put 1 false 14,  -- 12
   Ins.put 1 true 15,  -- 13
   Ins.put 2 false 11,  -- 14
   Ins.put 2 true 11,  -- 15
   Ins.take 2 (pointer ops 27 19 0) 17 18,  -- 16
   Ins.put 7 false 16,  -- 17
   Ins.put 7 true 16,  -- 18
   Ins.take 1 20 19 19,  -- 19
   Ins.put 6 false 21,  -- 20
   Ins.take 1 25 22 23,  -- 21
   Ins.put 6 false 24,  -- 22
   Ins.put 6 true 24,  -- 23
   Ins.put 6 true 21,  -- 24
   Ins.take 2 26 25 25,  -- 25
   Ins.take 0 0 26 26] ++ interpreter ops 27 batchPorts  -- 26

variable (ops : Code)
theorem batchLen : (batchCode ops).length = batchEnd ops := by
  rw [batchCode,lenCat,interpreter,interpSize]
  rfl

theorem batchPlace : Placed (batchCode ops) 27 (interpreter ops 27 batchPorts) := by
  have h := placed (batchCode ops)
  unfold batchCode at h
  exact (placedParts h).right

theorem bpc0 : At (batchCode ops) 0 (.take 5 (batchEnd ops) 1 1) := rfl
theorem bpc1 : At (batchCode ops) 1 (.take 4 6 2 2) := rfl
theorem bpc2 : At (batchCode ops) 2 (.put 8 false 3) := rfl
theorem bpc3 : At (batchCode ops) 3 (.take 3 4 4 5) := rfl
theorem bpc4 : At (batchCode ops) 4 (.put 2 false 1) := rfl
theorem bpc5 : At (batchCode ops) 5 (.put 2 true 1) := rfl
theorem bpc6 : At (batchCode ops) 6 (.take 2 9 7 8) := rfl
theorem bpc7 : At (batchCode ops) 7 (.put 0 false 6) := rfl
theorem bpc8 : At (batchCode ops) 8 (.put 0 true 6) := rfl
theorem bpc9 : At (batchCode ops) 9 (.take 8 11 10 10) := rfl
theorem bpc10 : At (batchCode ops) 10 (.put 4 false 9) := rfl
theorem bpc11 : At (batchCode ops) 11 (.take 7 16 12 13) := rfl
theorem bpc12 : At (batchCode ops) 12 (.put 1 false 14) := rfl
theorem bpc13 : At (batchCode ops) 13 (.put 1 true 15) := rfl
theorem bpc14 : At (batchCode ops) 14 (.put 2 false 11) := rfl
theorem bpc15 : At (batchCode ops) 15 (.put 2 true 11) := rfl
theorem bpc16 : At (batchCode ops) 16 (.take 2 (pointer ops 27 19 0) 17 18) := rfl
theorem bpc17 : At (batchCode ops) 17 (.put 7 false 16) := rfl
theorem bpc18 : At (batchCode ops) 18 (.put 7 true 16) := rfl
theorem bpc19 : At (batchCode ops) 19 (.take 1 20 19 19) := rfl
theorem bpc20 : At (batchCode ops) 20 (.put 6 false 21) := rfl
theorem bpc21 : At (batchCode ops) 21 (.take 1 25 22 23) := rfl
theorem bpc22 : At (batchCode ops) 22 (.put 6 false 24) := rfl
theorem bpc23 : At (batchCode ops) 23 (.put 6 true 24) := rfl
theorem bpc24 : At (batchCode ops) 24 (.put 6 true 21) := rfl
theorem bpc25 : At (batchCode ops) 25 (.take 2 26 25 25) := rfl
theorem bpc26 : At (batchCode ops) 26 (.take 0 0 26 26) := rfl

theorem pull4 {P : Listing} {p e l h : Nat} (t : At P p (.take 4 e l h)) (u v w x s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::s::r⟩ 1 ⟨popNext s e l h,u::v::w::x::s.drop 1::r⟩ :=
  Route.one (Step.take [u,v,w,x] s r t)
theorem push4 {P : Listing} {p j : Nat} {a : Bool} (t : At P p (.put 4 a j)) (u v w x s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::s::r⟩ 1 ⟨j,u::v::w::x::(a::s)::r⟩ :=
  Route.one (Step.put [u,v,w,x] s r t)
theorem pull5 {P : Listing} {p e l h : Nat} (t : At P p (.take 5 e l h)) (u v w x y s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::s::r⟩ 1 ⟨popNext s e l h,u::v::w::x::y::s.drop 1::r⟩ :=
  Route.one (Step.take [u,v,w,x,y] s r t)
theorem push5 {P : Listing} {p j : Nat} {a : Bool} (t : At P p (.put 5 a j)) (u v w x y s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::s::r⟩ 1 ⟨j,u::v::w::x::y::(a::s)::r⟩ :=
  Route.one (Step.put [u,v,w,x,y] s r t)
theorem pull6 {P : Listing} {p e l h : Nat} (t : At P p (.take 6 e l h)) (u v w x y b s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::s::r⟩ 1 ⟨popNext s e l h,u::v::w::x::y::b::s.drop 1::r⟩ :=
  Route.one (Step.take [u,v,w,x,y,b] s r t)
theorem push6 {P : Listing} {p j : Nat} {a : Bool} (t : At P p (.put 6 a j)) (u v w x y b s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::s::r⟩ 1 ⟨j,u::v::w::x::y::b::(a::s)::r⟩ :=
  Route.one (Step.put [u,v,w,x,y,b] s r t)
theorem pull7 {P : Listing} {p e l h : Nat} (t : At P p (.take 7 e l h)) (u v w x y b c s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::c::s::r⟩ 1 ⟨popNext s e l h,u::v::w::x::y::b::c::s.drop 1::r⟩ :=
  Route.one (Step.take [u,v,w,x,y,b,c] s r t)
theorem push7 {P : Listing} {p j : Nat} {a : Bool} (t : At P p (.put 7 a j)) (u v w x y b c s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::c::s::r⟩ 1 ⟨j,u::v::w::x::y::b::c::(a::s)::r⟩ :=
  Route.one (Step.put [u,v,w,x,y,b,c] s r t)
theorem pull8 {P : Listing} {p e l h : Nat} (t : At P p (.take 8 e l h)) (u v w x y b c z s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::c::z::s::r⟩ 1 ⟨popNext s e l h,u::v::w::x::y::b::c::z::s.drop 1::r⟩ :=
  Route.one (Step.take [u,v,w,x,y,b,c,z] s r t)
theorem push8 {P : Listing} {p j : Nat} {a : Bool} (t : At P p (.put 8 a j)) (u v w x y b c z s : Bits) (r : Bank) :
    Route P ⟨p,u::v::w::x::y::b::c::z::s::r⟩ 1 ⟨j,u::v::w::x::y::b::c::z::(a::s)::r⟩ :=
  Route.one (Step.put [u,v,w,x,y,b,c,z] s r t)
#print axioms batchLen
#print axioms batchPlace
#print axioms bpc0
#print axioms bpc1
#print axioms bpc2
#print axioms bpc3
#print axioms bpc4
#print axioms bpc5
#print axioms bpc6
#print axioms bpc7
#print axioms bpc8
#print axioms bpc9
#print axioms bpc10
#print axioms bpc11
#print axioms bpc12
#print axioms bpc13
#print axioms bpc14
#print axioms bpc15
#print axioms bpc16
#print axioms bpc17
#print axioms bpc18
#print axioms bpc19
#print axioms bpc20
#print axioms bpc21
#print axioms bpc22
#print axioms bpc23
#print axioms bpc24
#print axioms bpc25
#print axioms bpc26
#print axioms pull4
#print axioms push4
#print axioms pull5
#print axioms push5
#print axioms pull6
#print axioms push6
#print axioms pull7
#print axioms push7
#print axioms pull8
#print axioms push8
end SatReview.Gen.Hist.VM
