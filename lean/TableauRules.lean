import TableauSpace
namespace SatReview.Gen.Hist.VM.Tableau
open Names Iso
structure Marks where
  ctrl : Nat → Nat → Prop
  tape : Nat → Bool → Nat → Letter → Prop

def success (c : Code) (i : Nat) := finalBit c ⟨i,[],[]⟩

def premise (f : Nat → Letter → Prop) (a : Letter) : Feed → Prop
  | .read j => f j a
  | .literal b => some b = a

structure Rules (c : Code) (N t : Nat) (m : Marks) : Prop where
  jump : ∀ i, i ≤ c.length → ∀ a,
    m.ctrl t i → m.tape t (port (c.get? i)) 0 a →
    m.ctrl (t+1) (target c i a (c.get? i))
  copy : ∀ i, i ≤ c.length → ∀ d k, k < N → ∀ a,
    m.ctrl t i → premise (m.tape t d) a (feed d k (c.get? i)) →
    m.tape (t+1) d k a
  endCell : ∀ d, m.tape (t+1) d N none

structure Contains (c : Code) (N t : Nat) (m : Marks) (s : State) : Prop where
  here : m.ctrl t (pc c s.pc)
  data : ∀ d i, i ≤ N → m.tape t d i ((stack s d).get? i)

theorem follows {c : Code} {N t : Nat} {m : Marks} {s : State}
    (u : Contains c N t m s) (r : Rules c N t m)
    (e : ∀ d, (stack (step c s) d).get? N = none) :
    Contains c N (t+1) m (step c s) := by
  have h := address c s.pc
  constructor
  · rw [control]
    apply r.jump _ h.left _ u.here
    rw [h.right]
    exact u.data _ _ (Nat.zero_le _)
  intro d i l
  cases Nat.lt_or_ge i N with
  | inr b => rw [Nat.le_antisymm l b,e]; exact r.endCell d
  | inl b =>
    rw [localStep]
    apply r.copy _ h.left _ _ b _ u.here
    cases v : feed d i (c.get? (pc c s.pc)) with
    | literal => exact rfl
    | read j => exact u.data _ _ (Nat.le_trans (radius _ _ _ _ v) b)

def honest (c : Code) (s : Nat → State) : Marks :=
  ⟨fun t i => i = pc c (s t).pc,fun t d j a => (stack (s t) d).get? j = a⟩

theorem writes {c : Code} {N t : Nat} {s : Nat → State}
    (f : s (t+1) = step c (s t)) (e : ∀ d, (stack (s (t+1)) d).get? N = none) :
    Rules c N t (honest c s) := by
  constructor
  · intro i _ a h l
    have u : i = pc c (s t).pc := h
    have v : (stack (s t) (port (c.get? i))).get? 0 = a := l
    rw [u,(address _ _).right] at v
    show target c i a (c.get? i) = pc c (s (t+1)).pc
    rw [f,control,u,← v]
    rfl
  · intro i _ d k _ a h l
    have u : i = pc c (s t).pc := h
    show (stack (s (t+1)) d).get? k = a
    rw [f,localStep,← u]
    cases v : feed d k (c.get? i) <;> rw [v] at l <;> exact l
  exact e
#print axioms follows
#print axioms writes
end SatReview.Gen.Hist.VM.Tableau
