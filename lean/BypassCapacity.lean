import BypassFields
namespace SatReview.Gen.Hist.VM.Bypass
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial
def ceilingB (s : Nat) := K (s+13*s)
def capacityB (s : Nat) := ceilingB s + (2*ceilingB s+1)*s

structure Framed (a : Request) (g : Bits) : Prop where
  len : a.body.length = widthB a
  rank : ∀ x, x ∈ a.rank → x.pos = true
  body : ∀ x, x ∈ a.body → x.pos = true
  allocated : a.e+2 ≤ a.i
  written : a.i ≤ g.length

theorem signsReady {xs : Bus} {d : Nat} (p : ∀ x, x ∈ xs → x.pos = true)
    (b : (Trial.pack xs []).length ≤ d) : Trial.Ready d xs :=
  fun x hx => ⟨p x hx,Nat.le_trans (Divider.keyFits xs x hx) b⟩

theorem sufficient {a : Request} {g : Bits} (h : Framed a g) (r : Bank) :
    Enough a (capacityB (volumeB a g r)) := by
  let s := volumeB a g r
  have v := provided a g r
  have i := Nat.le_trans h.written v.left
  have p := v.right.right
  have w := p.right.right.right
  have b := Nat.le_of_succ_le w
  have big : s ≤ ceilingB s := by
    have t := Nat.mul_le_mul_right (s+13*s) (by decide : 1 ≤ 2)
    rw [Nat.one_mul] at t
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans t (Nat.le_succ _))
  have c : K (a.e+2) ≤ ceilingB s :=
    kMono (Nat.le_trans (Nat.le_trans h.allocated i) (Nat.le_add_right _ _))
  have m : (diff a).Room (ceilingB s) :=
    ⟨c,kMono (Nat.add_le_add i (Nat.mul_le_mul (by decide : 5 ≤ 13) b)),
      signsReady h.rank (Nat.le_trans p.left big),Nat.le_trans b big⟩
  have t := boundPack (sumReady m)
  rw [sumLen] at t
  have j : ceilingB s ≤ capacityB s := Nat.le_add_right _ _
  have u := Nat.le_trans big j
  exact ⟨Nat.le_trans c j,Nat.le_trans (kMono (Nat.add_le_add i (Nat.mul_le_mul_left 13 b))) j,
    Nat.le_trans w u,signsReady h.rank (Nat.le_trans p.left u),
    signsReady h.body (Nat.le_trans p.right.right.left u),h.len,Nat.le_trans v.right.left u,
    Nat.le_trans p.right.left u,Nat.le_trans p.left u,
    Nat.le_trans t (Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_add_left _ _)),
    Nat.le_trans p.right.right.left u⟩
#print axioms signsReady
#print axioms sufficient
end SatReview.Gen.Hist.VM.Bypass
