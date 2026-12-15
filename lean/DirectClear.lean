import DirectTags
namespace SatReview.Gen.Hist.VM.Direct
open Names Iso Aff Selector
theorem drain {p e : Nat} (xs : Bank) (t : At code p (.take xs.length e p p))
    (x : Bits) (r : Bank) :
    Route code ⟨p,xs++(x::r)⟩ (x.length+1) ⟨e,xs++([]::r)⟩ := by
  induction x with
  | nil => exact Route.one (Step.take xs [] r t)
  | cons v x ih =>
    rw [List.length_cons,Nat.add_comm (x.length+1)]
    cases v <;> exact (Route.one (Step.take xs (_::x) r t)).join ih

def leave : Bool → Nat
  | false => 42
  | true => 58

theorem drainTime (a b c d e : Nat) :
    a+1+(b+1+(c+1+(d+1+(e+1)))) = a+(b+(c+(d+(e+0))))+5 := by
  repeat rw [Nat.add_assoc]
  repeat rw [Nat.add_comm 1 (_+_)]
  repeat rw [Nat.add_assoc]

theorem clean (v : Bool) (a b c d e : Bits) (r : Bank) :
    Route code ⟨back v,a::b::c::d::e::r⟩ (mass [a,b,c,d,e]+5)
      ⟨leave v,[]::[]::[]::[]::[]::r⟩ := by
  have z : mass [a,b,c,d,e] = a.length+(b.length+(c.length+(d.length+(e.length+0)))) := rfl
  rw [z,← drainTime]
  cases v with
  | false =>
    exact (drain [] tag32 a (b::c::d::e::r)).join ((drain [[]] tag33 b (c::d::e::r)).join ((drain [[],[]] tag34 c (d::e::r)).join ((drain [[],[],[]] tag35 d (e::r)).join ((drain [[],[],[],[]] tag36 e r)))))
  | true =>
    exact (drain [] tag37 a (b::c::d::e::r)).join ((drain [[]] tag38 b (c::d::e::r)).join ((drain [[],[]] tag39 c (d::e::r)).join ((drain [[],[],[]] tag40 d (e::r)).join ((drain [[],[],[],[]] tag41 e r)))))
#print axioms drain
#print axioms drainTime
#print axioms clean
end SatReview.Gen.Hist.VM.Direct
