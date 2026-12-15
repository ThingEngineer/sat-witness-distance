import DetSeedCopy
namespace SatReview.Gen.Hist.VM.DetSeed
open Names Iso Aff Selector Schedule Query Forge SatReview.Gen.Hist.VM.Emit SatReview.Gen.Hist.VM.Start SatReview.Gen.Hist.VM.Trial SatReview.Gen.Hist.VM.Flow
def bump := put 8 true ;; put 9 true
def line (y v : Bits) (n : Nat) (a b : Bits) (r : Bank) :=
  []::y::v::[]::[]::[]::[]::Roster.ticks n::a::b::r

theorem extend (d : Nat) (y v : Bits) (n : Nat) (a : Bits) (r : Bank) :
    Forge.Walk d 7 bump n (line y v n a [] r)
      (line y v 0 (markers n a) (ones n) r) := by
  let x : Bank := [[],y,v,[],[],[],[]]
  have aux (t : Nat) (u w : Bits) :
      Good d bump (line y v t u w r) (line y v t (true::u) (true::w) r) :=
    (Forge.write d (x++[Roster.ticks t]) u (w::r) true).next
      (Forge.write d (x++[Roster.ticks t,true::u]) w r true)
  have j (m t : Nat) :
      Forge.Walk d 7 bump m (line y v m (markers t a) (ones t) r)
        (line y v 0 (markers (m+t) a) (ones (m+t)) r) := by
    induction m generalizing t with
    | zero => rw [Nat.zero_add]; exact Forge.Walk.nil _ _ _ _
    | succ m u =>
      rw [Nat.succ_add,← Nat.add_succ]
      have f := (once x (Roster.ticks m) (markers t a::ones t::r)
        (aux m (markers t a) (ones t))).append (u (t+1))
      rw [Nat.add_comm 1 m] at f
      exact f
  exact j n 0

def widen : Piece := ⟨(each 7 bump).code,Forge.price (each 7 bump)⟩
theorem widenOk (y v : Bits) (n : Nat) (r : Bank) :
    Executes widen (line y v n y [] r)
      ([]::y::v::[]::[]::[]::[]::[]::markers n y::ones n::r) := by
  let x : Bank := [[],y,v,[],[],[],[]]
  let z := line y v n y [] r
  let d := Flow.mass z
  have h := Character.marks (k:=n) (Flow.field (x:=z) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
  apply Flow.charge (p:=each 7 bump)
  exact Forge.Walk.exit x [] (markers n y::ones n::r) (extend d y v n y r) h
#print axioms extend
#print axioms widenOk
end SatReview.Gen.Hist.VM.DetSeed
