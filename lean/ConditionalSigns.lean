import SignedPower
namespace SatReview.Gen.Hist.Walsh
open Names
-- True represents +1. Repeated restrictions may be redundant or impossible.
def sign : Bool → Z
  | true => num 1
  | false => -num 1

def col (X : SignTable) (i t : Nat) := sign (X i t)
abbrev Pattern := List (Nat × Bool)

def mask (X : SignTable) (t : Nat) : Pattern → Nat
  | [] => 1
  | (i,b)::ps => bit (X i t == b)*mask X t ps

def freqAt (X : SignTable) (n : Nat) (ps : Pattern) :=
  sumFirst (fun t => mask X t ps) n

def earlier (i : Nat) (ps : Pattern) := Every (fun a : Nat × Bool => a.fst < i) ps

def fourWise (n d : Nat) (X : SignTable) :=
  ∀ i, i < d → ∀ ps : Pattern, ps.length ≤ 3 → earlier i ps →
    freqAt X n ((i,true)::ps) = freqAt X n ((i,false)::ps)

def descending : Pattern → Prop
  | [] => True
  | (i,_)::ps => earlier i ps ∧ descending ps

variable {n d i : Nat} {X : SignTable}

theorem splitFreq (X : SignTable) (n i : Nat) (ps : Pattern) :
    freqAt X n ((i,true)::ps) + freqAt X n ((i,false)::ps) = freqAt X n ps := by
  unfold freqAt
  rw [← addSums]
  apply sumCongr
  intro t _
  rw [mask,mask,← Rank.addProduct]
  have e (b : Bool) : bit (b == true) + bit (b == false) = 1 := by cases b <;> rfl
  rw [e,Nat.one_mul]

theorem patternCount (h : fourWise n d X) (ps : Pattern) (l : ps.length ≤ 4)
    (a : earlier d ps) (s : descending ps) :
    2^ps.length * freqAt X n ps = n := by
  induction ps with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact (addConst 1 n).trans (Nat.mul_one _)
  | cons ib ps ih =>
    cases ib with
    | mk i b =>
      have q := Nat.le_of_succ_le_succ l
      have v := h i a.left ps q s.left
      have t := splitFreq X n i ps
      have e : 2 * freqAt X n ((i,b)::ps) = freqAt X n ps := by
        cases b with
        | false => rw [twiceN,← v]; rw [← v] at t; exact t
        | true => rw [twiceN,v]; rw [v] at t; exact t
      rw [List.length_cons,Nat.pow_succ,Rank.reassoc,e]
      exact ih (Nat.le_trans q (by decide)) a.right s.right

theorem signSq (b : Bool) : sq (sign b) = num 1 := by
  cases b with
  | true => rfl
  | false => exact sqNeg (num 1)

theorem signedMask (X : SignTable) (t i : Nat) (ps : Pattern) :
    col X i t * num (mask X t ps) = num (mask X t ((i,true)::ps)) +
      -num (mask X t ((i,false)::ps)) := by
  rw [col,mask,mask]
  cases X i t with
  | true =>
    have a : bit (true == true) = 1 := rfl
    have b : bit (true == false) = 0 := rfl
    rw [a,b,Nat.one_mul,Nat.zero_mul,sign,om]
    exact (az _).symm
  | false =>
    have a : bit (false == true) = 0 := rfl
    have b : bit (false == false) = 1 := rfl
    rw [a,b,Nat.one_mul,Nat.zero_mul,sign,nm,om,za]
#print axioms splitFreq
#print axioms patternCount
#print axioms signSq
#print axioms signedMask
end SatReview.Gen.Hist.Walsh
