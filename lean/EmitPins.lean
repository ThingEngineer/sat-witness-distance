import EmitClear
namespace SatReview.Gen.Hist.VM.Emit
open Names Iso Aff Selector Schedule Query Forge
inductive Pin where
  | a | b | c | z | base

def wire (v : Args) : Pin → Wire
  | .a => v.a
  | .b => v.b
  | .c => v.c
  | .z => v.z
  | .base => R

def owner : Pin → Forge.Block
  | .a => spill 1 11 ;; put 11 true
  | .b => spill 2 11 ;; put 11 true
  | .c => spill 3 11 ;; put 11 true
  | .z => spill 5 11 ;; put 11 true
  | .base => put 11 false ;; put 11 true

def stampOwner (x : Wire) (o : Bits) := token (digitsOf x) o

theorem ownerOk {d : Nat} (v : Args) (h : Fits v d) (p : Pin) (g s o : Bits) (r : Bank) :
    Good d (owner p) (work v g s o r) (work v g s (stampOwner (wire v p) o) r) := by
  have f (k : Bits) := write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]] k ([]::[]::r) true
  cases p with
  | a =>
    have z := saveAt (i:=1) (j:=11) (F:=fun U V => g::U::(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r)
      ⟨fun V => ⟨[g],(digitsOf v.b)::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,U,(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩
      (digitsOf v.a) o h.a
    exact z.next (f _)
  | b =>
    have z := saveAt (i:=2) (j:=11) (F:=fun U V => g::(digitsOf v.a)::U::(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r)
      ⟨fun V => ⟨[g,(digitsOf v.a)],(digitsOf v.c)::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,(digitsOf v.a),U,(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩
      (digitsOf v.b) o h.b
    exact z.next (f _)
  | c =>
    have z := saveAt (i:=3) (j:=11) (F:=fun U V => g::(digitsOf v.a)::(digitsOf v.b)::U::s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r)
      ⟨fun V => ⟨[g,(digitsOf v.a),(digitsOf v.b)],s::(digitsOf v.z)::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,(digitsOf v.a),(digitsOf v.b),U,s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩
      (digitsOf v.c) o h.c
    exact z.next (f _)
  | z =>
    have z := saveAt (i:=5) (j:=11) (F:=fun U V => g::(digitsOf v.a)::(digitsOf v.b)::(digitsOf v.c)::s::U::[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r)
      ⟨fun V => ⟨[g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s],[v.a.pos]::[v.b.pos]::[v.c.pos]::[v.z.pos]::[]::V::[]::[]::r,rfl,fun _ => rfl⟩,fun U => ⟨[g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,U,[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]],[]::[]::r,rfl,fun _ => rfl⟩⟩
      (digitsOf v.z) o h.z
    exact z.next (f _)
  | base => exact (write d [g,(digitsOf v.a),(digitsOf v.b),(digitsOf v.c),s,(digitsOf v.z),[v.a.pos],[v.b.pos],[v.c.pos],[v.z.pos],[]] o ([]::[]::r) false).next (f _)
#print axioms ownerOk
end SatReview.Gen.Hist.VM.Emit
