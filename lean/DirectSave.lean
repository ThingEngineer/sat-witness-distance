import DirectCheck
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem move0 (s0 s1 s2 s3 s4 s5 : Bits) (r : Bank) :
    Route code ⟨0,s0::s1::s2::s3::s4::s5::r⟩ (2*s0.length+1)
      ⟨3,[]::s1::s2::s3::s4::(rev s0 s5)::r⟩ := by
  induction s0 generalizing s5 with
  | nil => exact take0 tag0 [] (s1::s2::s3::s4::s5::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((take0 tag0 (false::q) (s1::s2::s3::s4::s5::r)).join (push5 tag1 q s1 s2 s3 s4 s5 (r))).join (ih (false::s5))
    | true => exact ((take0 tag0 (true::q) (s1::s2::s3::s4::s5::r)).join (push5 tag2 q s1 s2 s3 s4 s5 (r))).join (ih (true::s5))

theorem move3 (s0 s1 s2 s3 s4 s5 s6 s7 : Bits) (r : Bank) :
    Route code ⟨3,s0::s1::s2::s3::s4::s5::s6::s7::r⟩ (2*s2.length+1)
      ⟨6,s0::s1::[]::s3::s4::s5::s6::(rev s2 s7)::r⟩ := by
  induction s2 generalizing s7 with
  | nil => exact take2 tag3 s0 s1 [] (s3::s4::s5::s6::s7::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((take2 tag3 s0 s1 (false::q) (s3::s4::s5::s6::s7::r)).join (push7 tag4 s0 s1 q s3 s4 s5 s6 s7 (r))).join (ih (false::s7))
    | true => exact ((take2 tag3 s0 s1 (true::q) (s3::s4::s5::s6::s7::r)).join (push7 tag5 s0 s1 q s3 s4 s5 s6 s7 (r))).join (ih (true::s7))

theorem move6 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Bits) (r : Bank) :
    Route code ⟨6,s0::s1::s2::s3::s4::s5::s6::s7::s8::r⟩ (2*s3.length+1)
      ⟨9,s0::s1::s2::[]::s4::s5::s6::s7::(rev s3 s8)::r⟩ := by
  induction s3 generalizing s8 with
  | nil => exact pull3 tag6 s0 s1 s2 [] (s4::s5::s6::s7::s8::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull3 tag6 s0 s1 s2 (false::q) (s4::s5::s6::s7::s8::r)).join (push8 tag7 s0 s1 s2 q s4 s5 s6 s7 s8 (r))).join (ih (false::s8))
    | true => exact ((pull3 tag6 s0 s1 s2 (true::q) (s4::s5::s6::s7::s8::r)).join (push8 tag8 s0 s1 s2 q s4 s5 s6 s7 s8 (r))).join (ih (true::s8))

theorem move13 (s0 s1 s2 s3 s4 s5 s6 : Bits) (r : Bank) :
    Route code ⟨13,s0::s1::s2::s3::s4::s5::s6::r⟩ (2*s1.length+1)
      ⟨16,s0::[]::s2::s3::s4::s5::(rev s1 s6)::r⟩ := by
  induction s1 generalizing s6 with
  | nil => exact take1 tag13 s0 [] (s2::s3::s4::s5::s6::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((take1 tag13 s0 (false::q) (s2::s3::s4::s5::s6::r)).join (push6 tag14 s0 q s2 s3 s4 s5 s6 (r))).join (ih (false::s6))
    | true => exact ((take1 tag13 s0 (true::q) (s2::s3::s4::s5::s6::r)).join (push6 tag15 s0 q s2 s3 s4 s5 s6 (r))).join (ih (true::s6))
#print axioms move0
#print axioms move3
#print axioms move6
#print axioms move13
end SatReview.Gen.Hist.VM.Direct
