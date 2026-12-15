import DirectSave
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem move16 (s0 s1 s2 s3 s4 s5 s6 : Bits) (r : Bank) :
    Route code ⟨16,s0::s1::s2::s3::s4::s5::s6::r⟩ (3*s6.length+1)
      ⟨21,s0::(rev s6 s1)::(rev s6 s2)::s3::s4::s5::[]::r⟩ := by
  induction s6 generalizing s1 s2 with
  | nil => exact pull6 tag16 s0 s1 s2 s3 s4 s5 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*q.length),Nat.add_assoc]
    cases v with
    | false => exact (((pull6 tag16 s0 s1 s2 s3 s4 s5 (false::q) (r)).join (put1 tag17 s0 s1 (s2::s3::s4::s5::q::r))).join (put2 tag18 s0 (false::s1) s2 (s3::s4::s5::q::r))).join (ih (false::s1) (false::s2))
    | true => exact (((pull6 tag16 s0 s1 s2 s3 s4 s5 (true::q) (r)).join (put1 tag19 s0 s1 (s2::s3::s4::s5::q::r))).join (put2 tag20 s0 (true::s1) s2 (s3::s4::s5::q::r))).join (ih (true::s1) (true::s2))

theorem move21 (s0 s1 s2 s3 s4 s5 s6 : Bits) (r : Bank) :
    Route code ⟨21,s0::s1::s2::s3::s4::s5::s6::r⟩ (2*s2.length+1)
      ⟨24,s0::s1::[]::s3::s4::s5::(rev s2 s6)::r⟩ := by
  induction s2 generalizing s6 with
  | nil => exact take2 tag21 s0 s1 [] (s3::s4::s5::s6::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((take2 tag21 s0 s1 (false::q) (s3::s4::s5::s6::r)).join (push6 tag22 s0 s1 q s3 s4 s5 s6 (r))).join (ih (false::s6))
    | true => exact ((take2 tag21 s0 s1 (true::q) (s3::s4::s5::s6::r)).join (push6 tag23 s0 s1 q s3 s4 s5 s6 (r))).join (ih (true::s6))

theorem move24 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Bits) (r : Bank) :
    Route code ⟨24,s0::s1::s2::s3::s4::s5::s6::s7::s8::s9::r⟩ (2*s9.length+1)
      ⟨27,s0::s1::(rev s9 s2)::s3::s4::s5::s6::s7::s8::[]::r⟩ := by
  induction s9 generalizing s2 with
  | nil => exact pull9 tag24 s0 s1 s2 s3 s4 s5 s6 s7 s8 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull9 tag24 s0 s1 s2 s3 s4 s5 s6 s7 s8 (false::q) (r)).join (put2 tag25 s0 s1 s2 (s3::s4::s5::s6::s7::s8::q::r))).join (ih (false::s2))
    | true => exact ((pull9 tag24 s0 s1 s2 s3 s4 s5 s6 s7 s8 (true::q) (r)).join (put2 tag26 s0 s1 s2 (s3::s4::s5::s6::s7::s8::q::r))).join (ih (true::s2))

theorem move27 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Bits) (r : Bank) :
    Route code ⟨27,s0::s1::s2::s3::s4::s5::s6::s7::s8::s9::r⟩ (3*s2.length+1)
      ⟨81,(rev s2 s0)::s1::[]::s3::s4::s5::s6::s7::s8::(rev s2 s9)::r⟩ := by
  induction s2 generalizing s0 s9 with
  | nil => exact take2 tag27 s0 s1 [] (s3::s4::s5::s6::s7::s8::s9::r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (3*q.length),Nat.add_assoc]
    cases v with
    | false => exact (((take2 tag27 s0 s1 (false::q) (s3::s4::s5::s6::s7::s8::s9::r)).join (put0 tag28 s0 (s1::q::s3::s4::s5::s6::s7::s8::s9::r))).join (push9 tag29 (false::s0) s1 q s3 s4 s5 s6 s7 s8 s9 (r))).join (ih (false::s0) (false::s9))
    | true => exact (((take2 tag27 s0 s1 (true::q) (s3::s4::s5::s6::s7::s8::s9::r)).join (put0 tag30 s0 (s1::q::s3::s4::s5::s6::s7::s8::s9::r))).join (push9 tag31 (true::s0) s1 q s3 s4 s5 s6 s7 s8 s9 (r))).join (ih (true::s0) (true::s9))
#print axioms move16
#print axioms move21
#print axioms move24
#print axioms move27
end SatReview.Gen.Hist.VM.Direct
