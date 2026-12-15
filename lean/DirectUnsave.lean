import DirectCopy
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem move49 (s0 s1 s2 s3 s4 s5 : Bits) (r : Bank) :
    Route code ⟨49,s0::s1::s2::s3::s4::s5::r⟩ (2*s5.length+1)
      ⟨52,(rev s5 s0)::s1::s2::s3::s4::[]::r⟩ := by
  induction s5 generalizing s0 with
  | nil => exact pull5 tag49 s0 s1 s2 s3 s4 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull5 tag49 s0 s1 s2 s3 s4 (false::q) (r)).join (put0 tag50 s0 (s1::s2::s3::s4::q::r))).join (ih (false::s0))
    | true => exact ((pull5 tag49 s0 s1 s2 s3 s4 (true::q) (r)).join (put0 tag51 s0 (s1::s2::s3::s4::q::r))).join (ih (true::s0))

theorem move52 (s0 s1 s2 s3 s4 s5 s6 s7 : Bits) (r : Bank) :
    Route code ⟨52,s0::s1::s2::s3::s4::s5::s6::s7::r⟩ (2*s7.length+1)
      ⟨55,s0::s1::(rev s7 s2)::s3::s4::s5::s6::[]::r⟩ := by
  induction s7 generalizing s2 with
  | nil => exact pull7 tag52 s0 s1 s2 s3 s4 s5 s6 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull7 tag52 s0 s1 s2 s3 s4 s5 s6 (false::q) (r)).join (put2 tag53 s0 s1 s2 (s3::s4::s5::s6::q::r))).join (ih (false::s2))
    | true => exact ((pull7 tag52 s0 s1 s2 s3 s4 s5 s6 (true::q) (r)).join (put2 tag54 s0 s1 s2 (s3::s4::s5::s6::q::r))).join (ih (true::s2))

theorem move55 (s0 s1 s2 s3 s4 s5 s6 s7 s8 : Bits) (r : Bank) :
    Route code ⟨55,s0::s1::s2::s3::s4::s5::s6::s7::s8::r⟩ (2*s8.length+1)
      ⟨112,s0::s1::s2::(rev s8 s3)::s4::s5::s6::s7::[]::r⟩ := by
  induction s8 generalizing s3 with
  | nil => exact pull8 tag55 s0 s1 s2 s3 s4 s5 s6 s7 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull8 tag55 s0 s1 s2 s3 s4 s5 s6 s7 (false::q) (r)).join (push3 tag56 s0 s1 s2 s3 (s4::s5::s6::s7::q::r))).join (ih (false::s3))
    | true => exact ((pull8 tag55 s0 s1 s2 s3 s4 s5 s6 s7 (true::q) (r)).join (push3 tag57 s0 s1 s2 s3 (s4::s5::s6::s7::q::r))).join (ih (true::s3))

theorem move58 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : Bits) (r : Bank) :
    Route code ⟨58,s0::s1::s2::s3::s4::s5::s6::s7::s8::s9::r⟩ (2*s9.length+1)
      ⟨61,s0::s1::(rev s9 s2)::s3::s4::s5::s6::s7::s8::[]::r⟩ := by
  induction s9 generalizing s2 with
  | nil => exact pull9 tag58 s0 s1 s2 s3 s4 s5 s6 s7 s8 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull9 tag58 s0 s1 s2 s3 s4 s5 s6 s7 s8 (false::q) (r)).join (put2 tag59 s0 s1 s2 (s3::s4::s5::s6::s7::s8::q::r))).join (ih (false::s2))
    | true => exact ((pull9 tag58 s0 s1 s2 s3 s4 s5 s6 s7 s8 (true::q) (r)).join (put2 tag60 s0 s1 s2 (s3::s4::s5::s6::s7::s8::q::r))).join (ih (true::s2))

theorem move61 (s0 s1 s2 : Bits) (r : Bank) :
    Route code ⟨61,s0::s1::s2::r⟩ (2*s2.length+1)
      ⟨64,(rev s2 s0)::s1::[]::r⟩ := by
  induction s2 generalizing s0 with
  | nil => exact take2 tag61 s0 s1 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((take2 tag61 s0 s1 (false::q) (r)).join (put0 tag62 s0 (s1::q::r))).join (ih (false::s0))
    | true => exact ((take2 tag61 s0 s1 (true::q) (r)).join (put0 tag63 s0 (s1::q::r))).join (ih (true::s0))

theorem move64 (s0 s1 s2 s3 s4 s5 : Bits) (r : Bank) :
    Route code ⟨64,s0::s1::s2::s3::s4::s5::r⟩ (2*s5.length+1)
      ⟨67,s0::(rev s5 s1)::s2::s3::s4::[]::r⟩ := by
  induction s5 generalizing s1 with
  | nil => exact pull5 tag64 s0 s1 s2 s3 s4 [] (r)
  | cons v q ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (2*q.length),Nat.add_assoc]
    cases v with
    | false => exact ((pull5 tag64 s0 s1 s2 s3 s4 (false::q) (r)).join (put1 tag65 s0 s1 (s2::s3::s4::q::r))).join (ih (false::s1))
    | true => exact ((pull5 tag64 s0 s1 s2 s3 s4 (true::q) (r)).join (put1 tag66 s0 s1 (s2::s3::s4::q::r))).join (ih (true::s1))
#print axioms move49
#print axioms move52
#print axioms move55
#print axioms move58
#print axioms move61
#print axioms move64
end SatReview.Gen.Hist.VM.Direct
