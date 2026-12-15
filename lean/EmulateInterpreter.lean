import EmulateSingle
namespace SatReview.Gen.Hist.VM.Emulate
open Names Iso Aff Selector Schedule Query Forge TapeTM
def program (c : TapeTM.Table) (p : Nat) (out : Ports) :=
  Emulate.table (Emulate.address c p out.fault) out p c

inductive Ended (out : Ports) (r : Bank) : Bool × Bits → Config → Prop where
  | fault (b x y z w : Bits) : Ended out r (false,[]) ⟨out.fault,b::x::y::z::w::r⟩
  | halt (v : Bool) (b : Bits) (x : TapeTM.Cells) (y z w : Bits) :
      Ended out r (v,readout x) ⟨out.exit v,b::bits x::y::z::w::r⟩

theorem interpreter {P : Listing} {c : TapeTM.Table} {p : Nat} {out : Ports}
    (l : Placed P p (Emulate.program c p out)) (s : Snapshot) (b : Bits) (r : Bank) :
    let a := Emulate.address c p out.fault
    ∃ u, Route P (saved a s b r) (9*b.length+1) u ∧ Ended out r (TapeTM.compute c b.length s b) u := by
  intro a
  induction b generalizing s with
  | nil =>
    have z : TapeTM.compute c 0 s [] = (false,[]) := rfl
    rw [List.length_nil,z]
    cases e : c.get? s.pc with
    | none =>
      have h : a s.pc = out.fault := by rw [show a s.pc = Emulate.address c p out.fault s.pc from rfl,Emulate.address,e]
      exact ⟨_,(show Route P (saved a s [] r) 1 ⟨out.fault,[]::stacks s r⟩ from by
        unfold saved; rw [h]; exact (Route.stay _).weaken (Nat.zero_le _)),Ended.fault _ _ _ _ _⟩
    | some op =>
      have t := (locate l e).left
      have h : a s.pc = p+33*s.pc := by rw [show a s.pc = Emulate.address c p out.fault s.pc from rfl,Emulate.address,e]
      refine ⟨⟨out.fault,[]::stacks s r⟩,?_,Ended.fault _ _ _ _ _⟩
      show Route P (saved a s [] r) 1 _
      unfold saved
      rw [h]
      cases op <;> exact take0 t [] _
  | cons v b ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (9*b.length),Nat.add_assoc]
    cases e : c.get? s.pc with
    | none =>
      rw [TapeTM.compute,e]
      have h : a s.pc = out.fault := by rw [show a s.pc = Emulate.address c p out.fault s.pc from rfl,Emulate.address,e]
      refine ⟨⟨out.fault,(v::b)::stacks s r⟩,?_,Ended.fault _ _ _ _ _⟩
      unfold saved
      rw [h]
      exact (Route.stay _).weaken (Nat.zero_le _)
    | some op =>
      have t := locate l e
      have h : a s.pc = p+33*s.pc := by rw [show a s.pc = Emulate.address c p out.fault s.pc from rfl,Emulate.address,e]
      have j : saved a s (v::b) r = ⟨p+33*s.pc,(v::b)::stacks s r⟩ := by unfold saved; rw [h]
      rw [j]
      have stepOk (k : ∀ w, op ≠ .halt w) :
          ∃ u, Route P ⟨p+33*s.pc,(v::b)::stacks s r⟩ (9+(9*b.length+1)) u ∧
            Ended out r (TapeTM.compute c (b.length+1) s (v::b)) u := by
        rw [TapeTM.transition e k]
        cases ih (TapeTM.step s v op) with
        | intro u z => exact ⟨u,(tapeStep t.left t.right s v b r k).join z.left,z.right⟩
      cases op with
      | inspect _ _ _ _ => exact stepOk (by intro w f; cases f)
      | toss _ _ => exact stepOk (by intro w f; cases f)
      | halt w =>
        rw [TapeTM.compute,e]
        refine ⟨⟨out.exit w,b::stacks s r⟩,?_,Ended.halt w _ _ _ _ _⟩
        apply Route.weaken _ (Nat.le_trans (show 1 ≤ 9 by decide) (Nat.le_add_right _ _))
        cases v <;> exact take0 t.left _ _
#print axioms interpreter
end SatReview.Gen.Hist.VM.Emulate
