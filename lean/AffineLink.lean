import AffineEject
namespace SatReview.Gen.Hist.VM.Aff
open Names Iso
theorem pathExtend {c : Code} {s u : State} {n : Nat} (h : Path c s n u) (z : Code) :
    Path (c++z) s n u := by
  induction h with
  | stay => exact Path.stay _
  | push e => exact Path.push (getLeft _ _ _ _ e)
  | pop e => exact Path.pop (getLeft _ _ _ _ e)
  | join _ _ ih jh => exact ih.join jh

theorem linkSize (a : Nat → Nat) (p : Nat) (P : Listing) :
    (link a p P).length = offset P P.length := by
  induction P generalizing p with
  | nil => rfl
  | cons op P ih => rw [link,lenCat,spanExact,ih,List.length_cons,offset]

theorem endAddress (k : Nat) (P : Listing) :
    (compile k P).length = address k P P.length := by
  rw [compile,lenCat,bootSize,linkSize]
  rfl

def returned (k : Nat) (P : Listing) := compile k P ++ eject (address k P P.length)

theorem ejectLoaded (k : Nat) (P : Listing) :
    Loaded (returned k P) (address k P P.length) (eject (address k P P.length)) := by
  intro i op h
  unfold Fetch returned
  have t := getRight (compile k P) (eject (address k P P.length)) i
  rw [endAddress] at t
  exact t.trans h

theorem returnedPath (k : Nat) (P : Listing) (x y : Bits) (r : Bank) (n : Nat)
    (h : Route P (initial k x) n ⟨P.length,y::r⟩) :
    ∃ d, d ≤ runtime k x.length n + ejectTime y.length (pack r).length ∧
      Path (returned k P) ⟨0,x,[]⟩ d ⟨address k P P.length+8,y,[]⟩ := by
  cases routePath (D:=ceiling k x.length n) k h (Nat.le_refl _) with
  | intro i u =>
    have a := (atStart k P x).join u.right
    have b := pathExtend a (eject (address k P P.length))
    exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_left u.left _) _,
      b.join (ejectPath (ejectLoaded k P) y (pack r))⟩
#print axioms pathExtend
#print axioms linkSize
#print axioms endAddress
#print axioms ejectLoaded
#print axioms returnedPath
end SatReview.Gen.Hist.VM.Aff
