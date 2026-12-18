import DotsCrossKLocal
import DotsPrimarySystem

/-! Genuine Selmer system on the original curve.  The local primitives
are geometric points, while global boundaries use primary points only. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open G5.CTSk DotsCurve.Center AddCommGroup
open DotsCurve (byTwo atSite all_sites_iff)
open AstraSelmer (Γ ι Ω resGal)
open scoped Classical Topology

abbrev diagram (α β : ℚ) : System where
  A := Geom α β
  ρ := actHom (stable α β)
  one := by intro P; cases P <;> rfl
  mul := fun σ τ P => act_mul (h:=stable α β) σ τ P
  stable := act_stabilizer (stable α β)
  B v := LocalPoints (tri α β) (atSite v)
  ρv v := actHom (local_stable (tri α β) (atSite v))
  onev := by intro v P; cases P <;> rfl
  mulv v σ τ P := act_mul (h:=local_stable (tri α β) (atSite v)) σ τ P
  r v := specialize (tri α β) (atSite v)
  equiv v := specialize_act (tri α β) (atSite v)

abbrev SelInf (α β : ℚ) := (diagram α β).Sel

variable {α β : ℚ}

theorem genuine_local (f : ZOne (stable α β)) :
    (diagram α β).locallySplit f.val ↔ cl (stable α β) f ∈ sha (tri α β) := by
  have he : cl (stable α β) f ∈ sha (tri α β) ↔
      ∀ v, restrictH (tri α β) (atSite v) (cl (stable α β) f) = 0 :=
    all_sites_iff (fun F _ _ => restrictH (tri α β) F (cl (stable α β) f) = 0)
  rw [he]
  exact forall_congr' fun v =>
    (cl_zero_iff (restrictZ (tri α β) (atSite v) f)).symm

def integral (α β : ℚ) : (diagram α β).cycles →+ ZOne (stable α β) where
  toFun f := ⟨f.val,f.property.1,f.property.2.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def residual (α β : ℚ) : SelInf α β →+ HOne (stable α β) :=
  QuotientAddGroup.lift _ ((cl (stable α β)).comp (integral α β)) (by
    intro f h
    obtain ⟨P,_,he⟩ := ((diagram α β).cls_zero f).mp ((QuotientAddGroup.eq_zero_iff f).mpr h)
    change cl (stable α β) (integral α β f)=0
    exact (cl_zero_iff _).mpr ⟨P,fun σ => congrFun he σ⟩)

theorem residual_cls (f : (diagram α β).cycles) :
    residual α β ((diagram α β).cls f) = cl (stable α β) (integral α β f) := rfl

theorem residual_sha (z : SelInf α β) : residual α β z ∈ sha (tri α β) := by
  obtain ⟨f,rfl⟩ := (diagram α β).cls_surj z
  exact (genuine_local (integral α β f)).mp f.property.2.2.2

theorem residual_zero (h : ∀ P : Points α β, IsOfFinAddOrder P)
    (f : (diagram α β).cycles)
    (hf : cl (stable α β) (integral α β f) = 0) :
    (diagram α β).cls f=0 := by
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
  have ht : (2:ℕ)^n • f=0 := Subtype.ext hn
  obtain ⟨Q,hQ⟩ := (cl_zero_iff (integral α β f)).mp hf
  have he : (diagram α β).diff Q=f.val := funext hQ
  have hz : (diagram α β).diff ((2:ℕ)^n • Q)=0 := by
    rw [map_nsmul,he,hn]
  obtain ⟨P,hP⟩ := (act_fixed ((2:ℕ)^n • Q)).mp
    (fun σ => sub_eq_zero.mp (congrFun hz σ))
  obtain ⟨m,hm,hm'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h P)
  let B : Points α β →+ Geom α β :=
    pointHom (ι ℚ) (model_map (α:=α) (β:=β) (ι ℚ) rfl rfl)
  have hb : B P=(2:ℕ)^n • Q := hP
  have hz' : (m*2^n) • Q=0 := by
    rw [mul_smul,←hb,←map_nsmul,hm',map_zero]
  have hp : m*2^n ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero _ (by decide))
  obtain ⟨i,d,hd,hi⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp 2 (by decide)
  have ht' : d • (diagram α β).cls f=0 := by
    rw [←map_nsmul]
    apply ((diagram α β).cls_zero _).mpr
    refine ⟨d • Q,mem_primaryComponent.mpr ⟨i,?_⟩,?_⟩
    · rw [←mul_smul,←hi,hz']
    rw [map_nsmul,he]
    rfl
  have hh : (2:ℕ)^n • (diagram α β).cls f=0 := by rw [←map_nsmul,ht,map_zero]
  have hc : Nat.Coprime (2^n) d := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).pow_left n
  have h1 := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hh)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht')
  rw [hc.gcd_eq_one] at h1
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp h1

theorem residual_injective (h : ∀ P : Points α β, IsOfFinAddOrder P) :
    Function.Injective (residual α β) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f,rfl⟩ := (diagram α β).cls_surj z
  exact residual_zero h f hz

def atTwo (α β : ℚ) : (byTwo (SelInf α β)).ker → Sha α β := fun z =>
  ⟨residual α β z.val,residual_sha _,by
    change (2:ℕ) • residual α β z.val=0
    rw [←map_nsmul,show (2:ℕ) • z.val=0 from z.property,map_zero]⟩

theorem atTwo_inj (h : ∀ P : Points α β, IsOfFinAddOrder P) :
    Function.Injective (atTwo α β) := by
  intro x y he
  exact Subtype.ext (residual_injective h (congrArg Subtype.val he))

theorem atTwo_surj (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    Function.Surjective (atTwo α β) := by
  intro z
  obtain ⟨s,rfl⟩ := defect_surjective ha hb hab z
  obtain ⟨f,hf⟩ := class_surjective (tri α β) 2 s.val
  have h2 : (2:ℕ) • f.val=0 := f.property
  have hloc : cl (stable α β) f.val ∈ sha (tri α β) := by
    change forgetP (tri α β) 2 (torsionClass (tri α β) 2 f) ∈ sha (tri α β)
    rw [hf]
    exact s.property
  have ht : (2:ℕ) • f.val.val=0 := congrArg Subtype.val h2
  let c : (diagram α β).cycles := ⟨f.val.val,f.val.property.1,f.val.property.2,
      mem_primaryComponent.mpr ⟨1,by rw [pow_one];exact ht⟩,(genuine_local _).mpr hloc⟩
  have hx : (2:ℕ) • c = 0 := Subtype.ext ht
  have hy : (2:ℕ) • (diagram α β).cls c = 0 := by rw [←map_nsmul,hx,map_zero]
  refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
  change forgetP (tri α β) 2 (torsionClass (tri α β) 2 f) = forgetP (tri α β) 2 s.val
  rw [hf]

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.genuine_local
#print axioms DotsLift.CrossPrime.Triad.residual_injective
#print axioms DotsLift.CrossPrime.Triad.atTwo_surj
