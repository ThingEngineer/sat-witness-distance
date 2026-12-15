import EmitLine
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
def lineCode (w : Line) := copyLine w ;; copyLine w ;; signCode w.z ;; signCode w.y ;;
  signCode w.x ;; put 4 true
def stored (v : Args) (g : Bits) (ts : Rows) (tail : Bus) (r : Bank) :=
  work v g (Forge.signs ts) (ownerBits (Gen.slots ts tail)) r
def Issues (d : Nat) (p : Forge.Block) (v : Args) (path : Bits → Bits) (rs : Rows) :=
  ∀ (g : Bits) (ts : Rows) (tail : Bus) (r : Bank),
    Good d p (stored v (path g) ts tail r) (stored v g (rs++ts) tail r)

theorem lineOk {d : Nat} (v : Args) (h : Fits v d) (w : Line) :
    Issues d (lineCode w) v id [rowAt v w] := by
  intro g ts tail r
  let a := rowAt v w
  let e := ownerBits (Gen.slots ts tail)
  let s := Forge.signs ts
  let o := ownerTriple a (ownerTriple a e)
  have p := copyOk v h w g s e r
  have q := copyOk v h w g s (ownerTriple a e) r
  have i := signRef d v w.z g s o r
  have j := signRef d v w.y g (a.z.pos::s) o r
  have k := signRef d v w.x g (a.y.pos::a.z.pos::s) o r
  have l := signMarker d v g (a.x.pos::a.y.pos::a.z.pos::s) o r
  exact p.next (q.next (i.next (j.next (k.next l))))

variable {d : Nat} {p q : Forge.Block} {v : Args} {f u : Bits → Bits} {a b : Rows}
theorem Issues.thenDo (s : Issues d p v f a) (t : Issues d q v u b) :
    Issues d (p ;; q) v (fun g => f (u g)) (b++a) := by
  intro g ts tail r
  rw [Names.push]
  exact (s (u g) ts tail r).next (t g (a++ts) tail r)

theorem Issues.tag {P : Bool → Forge.Block} (z : Bool) (s : Issues d (P z) v f a) :
    Issues d (Forge.fork 0 P) v (fun g => z::f g) a := by
  intro g ts tail r
  let t := Gen.slots ts tail
  exact chooseBit [] (f g)
    (digitsOf v.a::digitsOf v.b::digitsOf v.c::Forge.signs ts::digitsOf v.z::
     [v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::ownerBits t::[]::[]::r) z P
    (s g ts tail r)
#print axioms lineOk
#print axioms Issues.thenDo
#print axioms Issues.tag
end SatReview.Gen.Hist.VM.Emit
