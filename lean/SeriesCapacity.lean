import SeriesUniform
namespace SatReview.Gen.Hist.VM.Series
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def space (s : Nat) := (2*bound s+1)*34+s
theorem rooms {d : Nat} (bs r : Bank) (h : ∀ b, b ∈ bs → List.length b ≤ d) :
    (VM.pack (bs++r)).length ≤ (2*d+1)*bs.length+(VM.pack r).length := by
  induction bs with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.zero_add]; exact Nat.le_refl _
  | cons b bs ih =>
    rw [List.cons_append,frameCost,List.length_cons,Nat.mul_succ,
      Nat.add_comm ((2*d+1)*bs.length),Nat.add_assoc]
    exact cellMono (h b (.head _)) (ih (fun x hx => h x (.tail _ hx)))

theorem cell {d : Nat} {x : Bits} {xs : Bank} (l : x.length ≤ d)
    (h : ∀ y, y ∈ xs → y.length ≤ d) : ∀ y, y ∈ x::xs → y.length ≤ d := by
  intro y hy
  cases hy with
  | head => exact l
  | tail _ t => exact h y t

theorem layout {s : Nat} (j g i z o x m f u : Bits) (r : Bank)
    (hj : j.length ≤ bound s)
    (hg : g.length ≤ bound s)
    (hi : i.length ≤ bound s)
    (hz : z.length ≤ bound s)
    (ho : o.length ≤ bound s)
    (hx : x.length ≤ bound s)
    (hm : m.length ≤ bound s)
    (hf : f.length ≤ bound s)
    (hu : u.length ≤ bound s)
    (hr : (VM.pack r).length ≤ s) :
    Flow.mass (Rebuild.home g i z o x m j (f::u::r)) ≤ space s := by
  let cells : Bank := [[],[],[],[],[],[],[],[],[],[],[],j,[],[],g,i,z,o,[],[],[],x,m,[],[],[],[],[],[],[],[],[],f,u]
  have b : ∀ y, y ∈ cells → y.length ≤ bound s := by
    repeat (apply cell; first | assumption | exact Nat.zero_le _)
    intro y h
    cases h
  exact Nat.le_trans (rooms cells r b) (Nat.add_le_add_left hr _)
#print axioms rooms
#print axioms cell
#print axioms layout
end SatReview.Gen.Hist.VM.Series
