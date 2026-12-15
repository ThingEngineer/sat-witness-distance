import ResolveLoop
namespace SatReview.Gen.Hist.VM.Resolve
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
theorem header (d : Nat) (x : Bank) (k : Nat) (s : Bits) (r : Bank) :
    Forge.Walk d x.length pass k (x++(unary k s::r)) (x++((false::s)::r)) := by
  induction k with
  | zero => exact Forge.Walk.nil _ _ _ _
  | succ k ih =>
    have u := (once x (unary k s) r (idle d _)).append ih
    rw [Nat.add_comm 1] at u
    exact u

variable {d n : Nat} {a : Request n}
def entry (a : Request n) (g : Bits) (r : Bank) :=
  readIn g (valKey a.i) (digitsOf a.p.one) a.p.zero a.xs (putCNF a.f []) r
def checked (a : Request n) := checkSource a.p a.xs (unpack a.f) a.i
def logAll (a : Request n) := (checkLog a.p a.xs (unpack a.f) a.i).gates
def records (a : Request n) := logAll a ++ [.pin (checked a).value]
def output (a : Request n) (g : Bits) (r : Bank) :=
  readIn (tape (records a) g) (valKey (checked a).next) (digitsOf (checked a).value)
    a.p.zero a.xs [] r
def code := each 8 pass ;; each 8 stepCode ;; simple 2 true true

theorem accept (h : Safe a d) (g : Bits) (r : Bank) :
    Good d code (entry a g r) (output a g r) := by
  have p := Forge.Walk.exit (panel a g 0) (putList (putList putLit) a.f []) ([]::[]::r)
    (header d _ n _ _) h.room.time
  have t := accumulator h (Nat.le_refl _)
  let x := (part a a.f.length).value
  let i := valKey (part a a.f.length).next
  let u := digitsOf a.p.zero::Splice.buf a.xs::[]::[]::[]::[]::[]::[]::r
  have v := simpleOk (i:=2) (r:=i::digitsOf x::u) x (tape (logPart a a.f.length) g) true
    ⟨[i],u,rfl,rfl⟩ t.right
  have y : x.pos = true := t.left
  rw [y] at v
  have k : (checked a).next = (part a a.f.length).next ∧
      (checked a).value = (part a a.f.length).value ∧ logAll a = logPart a a.f.length := by
    have eqn : a.f.length = (unpack a.f).length := (sourceSize a.f).symm
    rw [eqn]
    exact ⟨rfl,rfl,rfl⟩
  rw [output,records,tapeJoin,k.left,k.right.left,k.right.right]
  exact p.next ((loop h g r).next v)
#print axioms header
#print axioms accept
end SatReview.Gen.Hist.VM.Resolve
