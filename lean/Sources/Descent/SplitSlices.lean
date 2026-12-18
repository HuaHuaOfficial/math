import ReceiverSplitAxes
import ReceiverHecke

/-! Reindex the whole Hecke sum by the true split lines of a
finite-index additive lattice, without assuming a chosen basis reduces to eigenaxes. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
open Tate Velu UpperHalfPlane Return Return.Landing QSeries
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] {p N r:ℕ} {f:Form p N} {o:Oriented A f}
   {I:Ideal A} {H:AddSubgroup A} {y w:A} {π:A→+*ZMod N}

def form (S:Split A r) (d:Option (ZMod r)) : A→+ZMod r where
  toFun x := match d with
    | none => S.r x
    | some j => S.l x - j*S.r x
  map_zero' := by cases d <;> simp
  map_add' x y := by cases d <;> simp; ring

@[simp] theorem form_none (S:Split A r) (x:A) : form S none x = S.r x := rfl
@[simp] theorem form_some (S:Split A r) (a:ZMod r) (x:A) :
    form S (some a) x=S.l x - a*S.r x := rfl

variable {S:Split A r} {d:Option (ZMod r)}

theorem form_eq (x:A) : x ∈ S.sublat I d ↔ x∈I ∧ form S d x=0 := by
  cases d with
  | none => exact S.mem_right _
  | some k => rw [S.mem_left];simp [form,sub_eq_zero]

theorem keep (σ:A→+ZMod r) (i:ℤ) (x:A) :
    σ ((i:A)*x)=(i:ZMod r)*σ x := by rw [←zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

variable [Fact r.Prime]

def slice (S:Split A r) (H:AddSubgroup A) (d:Option (ZMod r)) := H ⊓ (form S d).ker

theorem slice_mem (x:A) : x∈slice S H d ↔ x∈H ∧ form S d x=0 := Iff.rfl

theorem slice_ideal (S:Split A r) (I:Ideal A) (d:Option (ZMod r)) :
    slice S I.toAddSubgroup d=S.sublat I d := by
  apply AddSubgroup.ext
  intro x
  rw [slice_mem,form_eq]
  rfl

def Supplies (S:Split A r) (H:AddSubgroup A) :=
  ∀u v:ZMod r,∃x∈H,S.l x=u ∧ S.r x=v

omit [Fact r.Prime] in
theorem Supplies.ideal (S:Split A r) (hi:Clean I r) :
    Supplies S I.toAddSubgroup := by
  intro u v
  obtain ⟨x,hx⟩ := S.pair_onto hi u v
  exact ⟨x,x.property,hx⟩

theorem Supplies.distinct (hi:Supplies S H) :
    Function.Injective (slice S H) := by
  rintro (_|a) (_|b) he
  · rfl
  · obtain ⟨x,hx,hl,hr⟩ := hi b 1
    have hh : x∈slice S H none := by rw [he];simp [slice_mem,hx,hl,hr]
    simp [slice_mem,hr] at hh
  · obtain ⟨x,hx,hl,hr⟩ := hi a 1
    have hh : x∈slice S H none := by rw [←he];simp [slice_mem,hx,hl,hr]
    simp [slice_mem,hr] at hh
  · obtain ⟨x,hx,hl,hr⟩ := hi a 1
    have hh : x∈slice S H (some b) := by rw [←he];simp [slice_mem,hx,hl,hr]
    have h0 := (slice_mem x).mp hh
    have h1 := h0.2
    rw [form_some,hl,hr,mul_one,sub_eq_zero] at h1
    exact congrArg some h1

theorem nonvanish (hi:Supplies S H) (h:Runs H y w) :
    form S d y≠0 ∨ form S d w≠0 := by
  by_contra! hzero
  have hs : ∃x∈H,form S d x=1 := by
    cases d with
    | none =>
      obtain ⟨x,hx,_,hr⟩ := hi 0 1
      exact ⟨x,hx,hr⟩
    | some a =>
      obtain ⟨x,hx,hl,hr⟩ := hi 1 0
      exact ⟨x,hx,by simp [form,hl,hr]⟩
  obtain ⟨x,hx,ht⟩ := hs
  obtain ⟨i,j,hy⟩ := (h x).mp hx
  rw [hy,map_add,keep,keep,hzero.1,hzero.2,mul_zero,mul_zero,zero_add] at ht
  exact zero_ne_one ht


theorem pivot (h:Runs H y w) (hy:form S d y≠0) (hw:form S d w=0) :
    Runs (slice S H d) ((r:A)*y) w := by
  refine Runs.mk ((slice_mem _).mpr ⟨by rw [←nsmul_eq_mul];exact H.nsmul_mem h.first _,?_⟩)
    ((slice_mem _).mpr ⟨h.second,hw⟩) ?_
  · rw [←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  intro x hx
  obtain ⟨hi,hz⟩ := (slice_mem _).mp hx
  obtain ⟨a,b,rfl⟩ := (h _).mp hi
  rw [map_add,keep,keep,hw,mul_zero,add_zero] at hz
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mp
    ((mul_eq_zero.mp hz).resolve_right hy)
  refine ⟨u,b,?_⟩
  push_cast
  ring

def part (y w:A) : Option (Fin r) → A
  | none => (r:A)*y
  | some i => y+(i.val:A)*w

def last (w:A) : Option (Fin r) → A
  | none => w
  | some _ => (r:A)*w

theorem arrange (S:Split A r) (hi:Supplies S H) (h:Runs H y w) :
    ∃E:Option (ZMod r) ≃ Option (Fin r),∀d,
      Runs (slice S H d) (part y w (E d)) (last w (E d)) := by
  have hh (d:Option (ZMod r)) :
      ∃i:Option (Fin r),Runs (slice S H d) (part y w i) (last w i) := by
    by_cases hw:form S d w=0
    · exact ⟨none,pivot h ((nonvanish hi h).resolve_right (not_not.mpr hw)) hw⟩
    let j:ZMod r := -form S d y / form S d w
    have hj := h.swap.shear (j.val:ℤ)
    rw [Int.cast_natCast] at hj
    refine ⟨some ⟨j.val,j.val_lt⟩,(pivot hj hw ?_).swap⟩
    rw [map_add,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    dsimp only [j]
    rw [div_mul_cancel₀ _ hw,add_neg_cancel]
  choose ι hι using hh
  have hinj : Function.Injective ι := by
    intro d₁ d₂ he
    have heq : slice S H d₁=slice S H d₂ := by
      apply AddSubgroup.ext
      intro x
      rw [hι d₁ x,hι d₂ x,he]
    exact hi.distinct heq
  have hbij : Function.Bijective ι := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj,by simp [ZMod.card]⟩
  exact ⟨Equiv.ofBijective ι hbij,hι⟩

def Wide (H:AddSubgroup A) := ∃k:ℕ,0<k ∧ ∀x:A,(k:A)*x∈H

theorem Wide.slice (hh:Wide H) (S:Split A r) (d:Option (ZMod r)) :
    Wide (Hilbert.slice S H d) := by
  obtain ⟨k,hk,hi⟩ := hh
  refine ⟨r*k,Nat.mul_pos (Fact.out : r.Prime).pos hk,fun x=>?_⟩
  rw [Nat.cast_mul,mul_assoc,←nsmul_eq_mul]
  refine ⟨H.nsmul_mem (hi x) _,show form S d (r • ((k:A)*x))=0 from ?_⟩
  rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem Supplies.wide (S:Split A r) {k:ℕ}
    (hk:¬r∣k) (hh:∀x:A,(k:A)*x∈H) : Supplies S H := by
  have hr : (k:ZMod r)≠0 := mt (CharP.cast_eq_zero_iff (ZMod r) r k).mp hk
  intro x y
  obtain ⟨z,hz,hz'⟩ := S.onto ((k:ZMod r)⁻¹*x) ((k:ZMod r)⁻¹*y)
  exact ⟨_,hh z,by rw [map_mul,map_natCast,hz,mul_inv_cancel_left₀ hr],
    by rw [map_mul,map_natCast,hz',mul_inv_cancel_left₀ hr]⟩

variable {n:ℕ} {e:A→+*ℤ_[2]} {u:U n} {D:Fibre e o n}

theorem Supplies.orbit (S:Split A r) (hi:Clean I r) (ho:2<r) :
    Supplies S (D.orbit I u) := by
  let k:ℕ := 2^(n+2)
  have h₂:(2:ZMod r)≠0 := by
    have hh : ¬r∣2 := Nat.not_dvd_of_pos_of_lt (by decide) ho
    exact_mod_cast (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp hh)
  have hr:(k:ZMod r)≠0 := by simp [k,h₂]
  intro x y
  obtain ⟨z,hz,hz'⟩ := S.pair_onto hi ((k:ZMod r)⁻¹*x) ((k:ZMod r)⁻¹*y)
  refine ⟨(k:A)*z.val,D.conductor_mem z.property u,?_,?_⟩
  · rw [map_mul,map_natCast,hz,mul_inv_cancel_left₀ hr]
  rw [map_mul,map_natCast,hz',mul_inv_cancel_left₀ hr]

theorem orbit_axes (S:Split A r) (hi:Clean I r) (D:Fibre e o n) (u:U n) :
    slice S (D.orbit I u) (some 0) = D.orbit (RingHom.ker S.l*I) u ∧
    slice S (D.orbit I u) none = D.orbit (RingHom.ker S.r*I) u := by
  rw [mul_comm (RingHom.ker S.l),mul_comm (RingHom.ker S.r),hi.ker_inf,hi.ker_inf]
  constructor
  · refine Eq.trans ?_ (D.toSplit.same_line S.l _)
    ext z
    simp [slice_mem,level,form]
  exact D.toSplit.same_line S.r _

theorem Wide.orbit [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
    (I:(Ideal A)⁰) (D:Fibre e o n) (u:U n) :
    Wide (D.orbit I.val u) := by
  refine ⟨2^(n+2)*Ideal.absNorm I.val,
    Nat.mul_pos (by positivity) (Ideal.absNorm_pos_of_nonZeroDivisors I),fun x=>?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact D.conductor_mem (I.val.mul_mem_right _ (Ideal.absNorm_mem I.val)) u

#print axioms arrange
#print axioms Supplies.orbit
#print axioms orbit_axes
#print axioms Wide.orbit
end DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
