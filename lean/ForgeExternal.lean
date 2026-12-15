import ForgeTriplet
namespace SatReview.Gen.Hist.VM.Forge
open Names Iso Aff Selector Schedule Query
def signs : Rows → Bits
  | [] => [false]
  | c::cs => true::c.x.pos::c.y.pos::c.z.pos::signs cs
def twiceRow := loadSigns ;; triplet ;; triplet
def rowBank (a : Bits) (j : Nat) (t : Bits) (r : Bank) := line a (binary j) [] [] [] t r

theorem oneRow {d : Nat} (j : Nat) (e : j+6 ≤ d) (c : Row) (a t : Bits) (r : Bank) :
    Walk d 0 twiceRow 1
      (rowBank (true::c.x.pos::c.y.pos::c.z.pos::a) j t r)
      (rowBank a (j+6) (trio (j+3) c.x.pos c.y.pos c.z.pos (trio j c.x.pos c.y.pos c.z.pos t)) r) := by
  let x := c.x.pos
  let y := c.y.pos
  let z := c.z.pos
  have p := signsOk d x y z a (binary j) t r
  have q := tripletOk j (Nat.le_trans (Nat.le_add_right (j+3) 3) e) a x y z [x] [y] [z] t r
  have s := tripletOk (j+3) e a x y z [] [] [] (trio j x y z t) r
  exact once [] (x::y::z::a) (binary j::[]::[]::[]::[]::[]::[]::[]::t::r)
    (p.next (q.next s))

theorem externalWalk {n d : Nat} (l : n ≤ d) (rs : Rows) (j : Nat) (h : j+6*rs.length ≤ n)
    (t : Bits) (r : Bank) :
    Walk d 0 twiceRow rs.length (rowBank (signs rs) j t r)
      (rowBank [false] (j+6*rs.length) (back (external n rs j h) t) r) := by
  induction rs generalizing j t with
  | nil => exact Walk.nil _ _ _ _
  | cons c cs ih =>
    have step : j+6+6*cs.length ≤ n := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc] at h
      exact h
    have p := oneRow j (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) step) l) c (signs cs) t r
    have z := ih (j+6) step (trio (j+3) c.x.pos c.y.pos c.z.pos (trio j c.x.pos c.y.pos c.z.pos t))
    have g : j+6*(c::cs).length = j+6+6*cs.length := by
      rw [List.length_cons,Nat.mul_succ,Nat.add_comm _ 6,← Nat.add_assoc]
    have e := p.append z
    rw [Nat.succ_add,Nat.zero_add,← g] at e
    exact e
#print axioms oneRow
#print axioms externalWalk
end SatReview.Gen.Hist.VM.Forge
