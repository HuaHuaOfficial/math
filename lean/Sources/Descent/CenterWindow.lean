import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! A finite-length alternative to a two-sided self-duality assertion
at the conductor-one center. It only tests reciprocity against the
specified class, not a perfect pairing of global cohomology groups.
The arithmetic realizations of these maps are separate problems. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Window
open PowerSeries Module
open scoped Classical

variable {k:Type} [Field k] {d n r s:ℕ} {f g:PowerSeries k}

theorem cancel_low (hr:f.order=r) (h:X^n ∣ g*f) : X^(n-r) ∣ g := by
  rw [X_pow_dvd_iff,←nat_le_order_iff,order_mul,hr] at h
  rw [X_pow_dvd_iff,←nat_le_order_iff]
  by_cases hn:r≤n
  · apply (ENat.add_le_add_iff_right (k:=(r:ENat)) (by simp)).mp
    rwa [←Nat.cast_add,Nat.sub_add_cancel hn]
  simp [Nat.sub_eq_zero_of_le ((lt_of_not_ge hn).le)]

def digits (k:Type) [Field k] (d:ℕ) : (Fin d→k) →ₗ[k] PowerSeries k where
  toFun v:=PowerSeries.mk (fun j=>if h:j<d then v ⟨j,h⟩ else 0)
  map_add' v w:=by ext j; rw [map_add,coeff_mk,coeff_mk,coeff_mk]; split <;>simp
  map_smul' a v:=by ext j; rw [RingHom.id_apply,coeff_smul,coeff_mk,coeff_mk]; split <;>simp

theorem digits_zero {v:Fin d→k} (h:X^d∣digits k d v) : v=0 := by
  funext i
  simpa [digits,i.isLt] using X_pow_dvd_iff.mp h i.val i.isLt

def lastBlock (k:Type) [Field k] (n s:ℕ) : PowerSeries k →ₗ[k] (Fin s→k) where
  toFun v i:=coeff (n-s+i.val) v
  map_add' v w:=by ext i; simp
  map_smul' a v:=by ext i; simp

theorem forget_lastBlock (h:X^(n-s)∣g) (hz:lastBlock k n s g=0) : X^n∣g := by
  rw [X_pow_dvd_iff]
  intro i hi
  by_cases ha:i<n-s
  · exact X_pow_dvd_iff.mp h i ha
  let j:Fin s:=⟨i-(n-s),by omega⟩
  have hy:=congrFun hz j
  change coeff (n-s+j.val) g=0 at hy
  rw [show n-s+j.val=i by simp only [j];omega] at hy
  exact hy

variable {C:Type} [AddCommGroup C] [Module k C]

/-- Reversed-index convention: O_i sits in O_{i+1} as the part with
zero outermost coefficient. Only middle exactness is needed. -/
theorem one_at_a_time (O:ℕ→Submodule k C) [∀i,FiniteDimensional k (O i)]
    (h0:finrank k (O 0)=0) (h1:finrank k (O 1)≤1)
    (at0:∀i,O (i+1) →ₗ[k] O 1)
    (cover:∀i,∀x:O (i+1),at0 i x=0 → x.val∈O i) (n:ℕ) :
    finrank k (O n)≤n := by
  induction n with
  | zero=>exact le_of_eq h0
  | succ i ih=>
    let f:LinearMap.ker (at0 i) →ₗ[k] O i :=
      { toFun:=fun x=>⟨x.val.val,cover i x.val x.property⟩
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl }
    have hh:Function.Injective f:=by
      intro x y h
      have hv:x.val.val=y.val.val:=congrArg (fun w:O i=>w.val) h
      exact Subtype.ext (Subtype.ext hv)
    have hu:=LinearMap.finrank_le_finrank_of_injective hh
    have hv:=Submodule.finrank_le (LinearMap.range (at0 i))
    have hs:=(at0 i).finrank_range_add_finrank_ker
    omega

variable [Module (PowerSeries k) C] [IsScalarTower k (PowerSeries k) C]
    {O H:Submodule k C} [FiniteDimensional k O] [FiniteDimensional k H]

/-- The singular local quotient of the strict group has at most s digits.
Its kernel and the multiples of the ordinary class are linearly disjoint:
they have respectively zero and nonzero first-place logarithms. -/
theorem bound (L Q:C→ₗ[k]PowerSeries k) (z:C) (hr:(L z).order=r)
    (hs:f.order=s)
    (hz:∀v:PowerSeries k,v • z∈O)
    (compat:∀v:PowerSeries k,X^d∣L (v • z)-v*L z)
    (strict:∀x∈H,X^d∣L x)
    (ordinary:∀x∈H,X^d∣Q x → x∈O)
    (reciprocity:∀x∈H,X^d∣Q x*f) :
    finrank k H+(d-r) ≤ finrank k O+s := by
  let T:H →ₗ[k] (Fin s→k) := (lastBlock k d s).comp (Q.comp H.subtype)
  have sub (x:LinearMap.ker T) : x.val.val ∈ O :=
    ordinary _ x.val.property (forget_lastBlock
      (cancel_low hs (reciprocity _ x.val.property)) x.property)
  let G:LinearMap.ker T × (Fin (d-r)→k) →ₗ[k] O :=
    { toFun:=fun w=>⟨w.1.val.val + digits k (d-r) w.2 • z,
        O.add_mem (sub w.1) (hz _)⟩
      map_add':=by
        intro u v
        apply Subtype.ext
        change u.1.val.val+v.1.val.val+digits k (d-r) (u.2+v.2) • z=
          u.1.val.val+digits k (d-r) u.2 • z+(v.1.val.val+digits k (d-r) v.2 • z)
        rw [map_add,add_smul,add_add_add_comm]
      map_smul':=by
        intro a u
        apply Subtype.ext
        change a • u.1.val.val+digits k (d-r) (a • u.2) • z=
          a • (u.1.val.val+digits k (d-r) u.2 • z)
        rw [map_smul,smul_assoc,smul_add] }
  have mono:Function.Injective G:=by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x,t⟩ he
    have heq:=congrArg Subtype.val he
    change x.val.val + digits k (d-r) t • z=0 at heq
    have hm:digits k (d-r) t • z= -x.val.val :=
      eq_neg_of_add_eq_zero_right heq
    have hP:X^d∣digits k (d-r) t*L z:=by
      have hV:=compat (digits k (d-r) t)
      rw [hm,map_neg] at hV
      have hl:X^d∣-L x.val.val:=dvd_neg.mpr (strict _ x.val.property)
      simpa using dvd_sub hl hV
    have ht:t=0:=digits_zero (cancel_low hr hP)
    rw [ht,map_zero,zero_smul,add_zero] at heq
    exact Prod.ext (Subtype.ext (Subtype.ext heq)) ht
  have hG:=LinearMap.finrank_le_finrank_of_injective mono
  rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] at hG
  have hS:=Submodule.finrank_le (LinearMap.range T)
  rw [Module.finrank_pi,Fintype.card_fin] at hS
  have hT:=T.finrank_range_add_finrank_ker
  omega

/-- Work at ONE precision d, with the ordinary subspace O(d−1) and
strict subspace H at the same previous depth (via shifted embedding).
A class z in O(d) with vanishing special fiber would occupy d−r more
dimensions in O(d−1), impossible at the stated determinant length. -/
theorem nonzero (O:ℕ→Submodule k C) [∀i,FiniteDimensional k (O i)]
    (h0:finrank k (O 0)=0) (h1:finrank k (O 1)≤1)
    (at0:∀i,O (i+1) →ₗ[k] O 1)
    (cover:∀i,∀x:O (i+1),at0 i x=0 → x.val∈O i)
    (stable:∀x∈O n,∀v:PowerSeries k,v • x∈O n)
    (L Q:C→ₗ[k]PowerSeries k) (z:O (n+1)) (hr:(L z.val).order=r)
    (hs:f.order=s)
    (compat:∀v:PowerSeries k,X^(n+1)∣L (v • z.val)-v*L z.val)
    (strict:∀x∈H,X^(n+1)∣L x)
    (ordinary:∀x∈H,X^(n+1)∣Q x → x∈O n)
    (reciprocity:∀x∈H,X^(n+1)∣Q x*f)
    (length:r+s≤finrank k H) : at0 n z≠0 := by
  intro h
  have hO:=one_at_a_time O h0 h1 at0 cover n
  have hb:=bound L Q z.val hr hs (stable _ (cover n z h)) compat strict ordinary reciprocity
  omega

#print axioms cancel_low
#print axioms one_at_a_time
#print axioms bound
#print axioms nonzero

end DotsCurve.Center.Window
