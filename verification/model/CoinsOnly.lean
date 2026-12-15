import StandardTheorems
open SatReview SatReview.Gen.Hist.VM SatReview.Gen.Hist.VM.TapeTM
open SatReview.Gen.Hist (coinTotal coinEq coinConst tapeMul)
namespace Control

-- Read a bit only when a random branch executes.
def lazyCoins (p : Table) : Nat → Snapshot → Bits → Bool × Bits
  | 0,_,_ => (false,[])
  | t+1,s,b =>
    match p.get? s.pc with
    | none => (false,[])
    | some (.halt v) => (v,readout s.a.here)
    | some (.toss z o) =>
        lazyCoins p t ⟨if readBit b 0 then o else z,s.a,s.b⟩ (b.drop 1)
    | some (.inspect d e z o) =>
        lazyCoins p t (act d s (select e z o (scan (if d then s.b else s.a).here))) b

def weight (f : Bool × Bits → Nat) (k : Nat) (g : Bits → Bool × Bits) :=
  coinTotal k (fun b => f (g b))

theorem flat (f : Bool × Bits → Nat) (t d : Nat) (x : Bool × Bits) (g h : Bits → Bool × Bits)
    (u : ∀ b, g b = x) (v : ∀ b, h b = x) :
    weight f (t+d) g = weight f t h * tapes d := by
  unfold weight
  rw [coinEq _ _ (fun _ => f x) (fun b _ => congrArg f (u b)),
    coinEq t _ (fun _ => f x) (fun b _ => congrArg f (v b)),coinConst,coinConst,tapeMul,
    SatReview.Rank.reassoc]

theorem pair (f : Bool × Bits → Nat) (n : Nat) (g h i : Bits → Bool × Bits)
    (u : ∀ b, g (false::b) = h b) (v : ∀ b, g (true::b) = i b) :
    weight f (n+1) g = weight f n h + weight f n i := by
  unfold weight
  rw [coinTotal]
  rw [coinEq n _ (fun b => f (h b)) (fun b _ => congrArg f (u b)),
    coinEq n _ (fun b => f (i b)) (fun b _ => congrArg f (v b))]

theorem noShift (f : Bool × Bits → Nat) (n : Nat) (g h : Bits → Bool × Bits)
    (u : ∀ b, g b = h b) : weight f n g = weight f n h :=
  coinEq _ _ _ (fun b _ => congrArg f (u b))

theorem twice (a b : Nat) : (a+a)*b = a*b + a*b := by
  rw [Nat.mul_comm (a+a),Nat.mul_add,Nat.mul_comm b]

theorem weighted (p : Table) (f : Bool × Bits → Nat) (t d : Nat) (s : Snapshot) :
    weight f (t+d) (lazyCoins p t s) = weight f t (compute p t s) * tapes d := by
  induction t generalizing d s with
  | zero => exact flat _ _ _ (false,[]) _ _ (fun _ => rfl) (fun _ => rfl)
  | succ t ih =>
    cases e : p.get? s.pc with
    | none =>
      exact flat _ _ _ (false,[]) _ _
        (fun b => by rw [lazyCoins,e]) (fun b => by rw [compute,e])
    | some c =>
      cases c with
      | halt v =>
        exact flat _ _ _ (v,readout s.a.here) _ _
          (fun b => by rw [lazyCoins,e]) (fun b => by rw [compute,e])
      | inspect j u z o =>
        let r := step s false (.inspect j u z o)
        have a := noShift f (t+1+d) (lazyCoins p (t+1) s) (lazyCoins p t r)
          (fun b => by rw [lazyCoins,e]; rfl)
        have g (v : Bool) (b : Bits) : compute p (t+1) s (v::b) = compute p t r b := by
          rw [compute,e]; rfl
        have h := pair f t (compute p (t+1) s) (compute p t r) (compute p t r) (g false) (g true)
        rw [a, Nat.add_right_comm t 1 d,Nat.add_assoc t d 1, ih (d+1) r,h,tapes,Nat.mul_add,twice]
      | toss z o =>
        let r := fun v => step s v (.toss z o)
        have a := pair f (t+d) (lazyCoins p (t+1) s) (lazyCoins p t (r false)) (lazyCoins p t (r true))
          (fun b => by rw [lazyCoins,e]; rfl) (fun b => by rw [lazyCoins,e]; rfl)
        have h := pair f t (compute p (t+1) s) (compute p t (r false)) (compute p t (r true))
          (fun b => by rw [compute,e]; rfl) (fun b => by rw [compute,e]; rfl)
        rw [Nat.add_right_comm t 1 d,a,h,ih,ih,Nat.mul_comm (_+_),Nat.mul_add,
          Nat.mul_comm (tapes d),Nat.mul_comm (tapes d)]

theorem fair (p : Table) (f : Bool × Bits → Nat) (t : Nat) (s : Snapshot) :
    weight f t (lazyCoins p t s) = weight f t (compute p t s) := by
  have h := weighted p f t 0 s
  rw [tapes,Nat.mul_one] at h
  exact h
#print axioms fair
end Control
#print axioms Control.flat
#print axioms Control.pair
#print axioms Control.noShift
#print axioms Control.twice
#print axioms Control.weighted
