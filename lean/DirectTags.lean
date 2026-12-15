import DirectFrame
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem pull9 {p e l h : Nat} (t : At code p (.take 9 e l h))
    (a b c d f g i j k s : Bits) (r : Bank) :
    Route code ⟨p,a::b::c::d::f::g::i::j::k::s::r⟩ 1
      ⟨popNext s e l h,a::b::c::d::f::g::i::j::k::s.drop 1::r⟩ :=
  Route.one (Step.take [a,b,c,d,f,g,i,j,k] s r t)

theorem push9 {p j : Nat} {v : Bool} (t : At code p (.put 9 v j))
    (a b c d f g i k m s : Bits) (r : Bank) :
    Route code ⟨p,a::b::c::d::f::g::i::k::m::s::r⟩ 1
      ⟨j,a::b::c::d::f::g::i::k::m::(v::s)::r⟩ :=
  Route.one (Step.put [a,b,c,d,f,g,i,k,m] s r t)

theorem tag0 : At code 0 (.take 0 3 1 2) := rfl
theorem tag1 : At code 1 (.put 5 false 0) := rfl
theorem tag2 : At code 2 (.put 5 true 0) := rfl
theorem tag3 : At code 3 (.take 2 6 4 5) := rfl
theorem tag4 : At code 4 (.put 7 false 3) := rfl
theorem tag5 : At code 5 (.put 7 true 3) := rfl
theorem tag6 : At code 6 (.take 3 9 7 8) := rfl
theorem tag7 : At code 7 (.put 8 false 6) := rfl
theorem tag8 : At code 8 (.put 8 true 6) := rfl
theorem tag9 : At code 9 (.take 1 16 10 11) := rfl
theorem tag10 : At code 10 (.put 6 false 13) := rfl
theorem tag11 : At code 11 (.put 6 true 12) := rfl
theorem tag12 : At code 12 (.put 9 true 9) := rfl
theorem tag13 : At code 13 (.take 1 16 14 15) := rfl
theorem tag14 : At code 14 (.put 6 false 13) := rfl
theorem tag15 : At code 15 (.put 6 true 13) := rfl
theorem tag16 : At code 16 (.take 6 21 17 19) := rfl
theorem tag17 : At code 17 (.put 1 false 18) := rfl
theorem tag18 : At code 18 (.put 2 false 16) := rfl
theorem tag19 : At code 19 (.put 1 true 20) := rfl
theorem tag20 : At code 20 (.put 2 true 16) := rfl
theorem tag21 : At code 21 (.take 2 24 22 23) := rfl
theorem tag22 : At code 22 (.put 6 false 21) := rfl
theorem tag23 : At code 23 (.put 6 true 21) := rfl
theorem tag24 : At code 24 (.take 9 27 25 26) := rfl
theorem tag25 : At code 25 (.put 2 false 24) := rfl
theorem tag26 : At code 26 (.put 2 true 24) := rfl
theorem tag27 : At code 27 (.take 2 81 28 30) := rfl
theorem tag28 : At code 28 (.put 0 false 29) := rfl
theorem tag29 : At code 29 (.put 9 false 27) := rfl
theorem tag30 : At code 30 (.put 0 true 31) := rfl
theorem tag31 : At code 31 (.put 9 true 27) := rfl
theorem tag32 : At code 32 (.take 0 33 32 32) := rfl
theorem tag33 : At code 33 (.take 1 34 33 33) := rfl
theorem tag34 : At code 34 (.take 2 35 34 34) := rfl
theorem tag35 : At code 35 (.take 3 36 35 35) := rfl
theorem tag36 : At code 36 (.take 4 42 36 36) := rfl
theorem tag37 : At code 37 (.take 0 38 37 37) := rfl
theorem tag38 : At code 38 (.take 1 39 38 38) := rfl
theorem tag39 : At code 39 (.take 2 40 39 39) := rfl
theorem tag40 : At code 40 (.take 3 41 40 40) := rfl
theorem tag41 : At code 41 (.take 4 58 41 41) := rfl
theorem tag42 : At code 42 (.take 9 47 43 44) := rfl
theorem tag43 : At code 43 (.put 0 true 42) := rfl
theorem tag44 : At code 44 (.put 9 false 45) := rfl
theorem tag45 : At code 45 (.take 0 16 46 46) := rfl
theorem tag46 : At code 46 (.put 9 true 45) := rfl
theorem tag47 : At code 47 (.take 0 48 47 47) := rfl
theorem tag48 : At code 48 (.take 6 49 48 48) := rfl
theorem tag49 : At code 49 (.take 5 52 50 51) := rfl
theorem tag50 : At code 50 (.put 0 false 49) := rfl
theorem tag51 : At code 51 (.put 0 true 49) := rfl
theorem tag52 : At code 52 (.take 7 55 53 54) := rfl
theorem tag53 : At code 53 (.put 2 false 52) := rfl
theorem tag54 : At code 54 (.put 2 true 52) := rfl
theorem tag55 : At code 55 (.take 8 112 56 57) := rfl
theorem tag56 : At code 56 (.put 3 false 55) := rfl
theorem tag57 : At code 57 (.put 3 true 55) := rfl
theorem tag58 : At code 58 (.take 9 61 59 60) := rfl
theorem tag59 : At code 59 (.put 2 false 58) := rfl
theorem tag60 : At code 60 (.put 2 true 58) := rfl
theorem tag61 : At code 61 (.take 2 64 62 63) := rfl
theorem tag62 : At code 62 (.put 0 false 61) := rfl
theorem tag63 : At code 63 (.put 0 true 61) := rfl
theorem tag64 : At code 64 (.take 5 67 65 66) := rfl
theorem tag65 : At code 65 (.put 1 false 64) := rfl
theorem tag66 : At code 66 (.put 1 true 64) := rfl
theorem tag67 : At code 67 (.take 6 68 67 67) := rfl
theorem tag68 : At code 68 (.take 7 69 68 68) := rfl
theorem tag69 : At code 69 (.take 8 113 69 69) := rfl
#print axioms pull9
#print axioms push9
#print axioms tag0
#print axioms tag1
#print axioms tag2
#print axioms tag3
#print axioms tag4
#print axioms tag5
#print axioms tag6
#print axioms tag7
#print axioms tag8
#print axioms tag9
#print axioms tag10
#print axioms tag11
#print axioms tag12
#print axioms tag13
#print axioms tag14
#print axioms tag15
#print axioms tag16
#print axioms tag17
#print axioms tag18
#print axioms tag19
#print axioms tag20
#print axioms tag21
#print axioms tag22
#print axioms tag23
#print axioms tag24
#print axioms tag25
#print axioms tag26
#print axioms tag27
#print axioms tag28
#print axioms tag29
#print axioms tag30
#print axioms tag31
#print axioms tag32
#print axioms tag33
#print axioms tag34
#print axioms tag35
#print axioms tag36
#print axioms tag37
#print axioms tag38
#print axioms tag39
#print axioms tag40
#print axioms tag41
#print axioms tag42
#print axioms tag43
#print axioms tag44
#print axioms tag45
#print axioms tag46
#print axioms tag47
#print axioms tag48
#print axioms tag49
#print axioms tag50
#print axioms tag51
#print axioms tag52
#print axioms tag53
#print axioms tag54
#print axioms tag55
#print axioms tag56
#print axioms tag57
#print axioms tag58
#print axioms tag59
#print axioms tag60
#print axioms tag61
#print axioms tag62
#print axioms tag63
#print axioms tag64
#print axioms tag65
#print axioms tag66
#print axioms tag67
#print axioms tag68
#print axioms tag69
end SatReview.Gen.Hist.VM.Direct
