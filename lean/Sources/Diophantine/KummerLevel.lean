import DotsFraction
import AstraPower

/-! The finite-denominator graphs landing in the *actual* continuous
cohomology group of geometric two-primary torsion. The graph quotient is
by coboundaries of two-primary geometric points, not all points. -/
noncomputable section
namespace DotsCurve
open AddCommGroup AstraSelmer
open scoped Classical
variable {m : ℚ} {n : ℕ} {P Q : Points m} {x y : primaryH m}

def extendPoint (m : ℚ) : Points m →+ Geom m := pointHom (ι ℚ) rfl

theorem extendPoint_inj : Function.Injective (extendPoint m) :=
  onPoints_injective (ι ℚ) rfl

theorem boundary_base (P : Points m) : boundary m (extendPoint m P)=0 := by
  apply Subtype.ext
  funext σ
  exact sub_eq_zero.mpr (act_base σ P)

theorem rational_of_boundary {R : Geom m} (hr : boundary m R=0) :
    ∃ P, extendPoint m P=R := by
  apply (act_fixed R).mp
  intro σ
  exact sub_eq_zero.mp (congrFun (congrArg Subtype.val hr) σ)

theorem geometric_div (hm : m≠0) (hl : m≠1) (n : ℕ) (R : Geom m) :
    ∃ T : Geom m, (2:ℕ)^n • T=R := by
  induction n with
  | zero => exact ⟨R,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨T,hT⟩ := geometric_half hm hl P
    exact ⟨T,by rw [pow_succ,mul_smul,two_smul,hT,hP]⟩

def LevelGraph (n : ℕ) (P : Points m) (x : primaryH m) : Prop :=
  ∃ (R : Geom m) (f : primaryZ m), (2:ℕ)^n • R=extendPoint m P ∧
    f.val=boundary m R ∧ primaryClass m f=x

theorem level_exists (hm : m≠0) (hl : m≠1) (n : ℕ) (P : Points m) :
    ∃ x, LevelGraph n P x := by
  obtain ⟨R,hR⟩ := geometric_div hm hl n (extendPoint m P)
  have h : boundary m R ∈ primaryZ m :=
    mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hR,boundary_base]⟩
  exact ⟨_,R,⟨_,h⟩,hR,rfl,rfl⟩

theorem LevelGraph.forget (h : LevelGraph n P x) : forgetPrimary m x=0 := by
  obtain ⟨R,f,_,hf,rfl⟩ := h
  rw [forget_class,hf,cl_boundary]

theorem LevelGraph.sub (h : LevelGraph n P x) (g : LevelGraph n Q y) :
    LevelGraph n (P-Q) (x-y) := by
  obtain ⟨R,f,hR,hf,rfl⟩ := h
  obtain ⟨T,z,hT,hz,rfl⟩ := g
  refine ⟨R-T,f-z,by rw [smul_sub,hR,hT,map_sub],?_,map_sub _ _ _⟩
  change f.val-z.val=_
  rw [hf,hz,map_sub]

theorem LevelGraph.shift (h : LevelGraph n P x) (k : ℕ) :
    LevelGraph (n+k) ((2:ℕ)^k • P) x := by
  obtain ⟨R,f,hR,hf,rfl⟩ := h
  exact ⟨R,f,by rw [add_comm n k,pow_add,mul_smul,hR,map_nsmul],hf,rfl⟩

/-- A finite-order geometric point with primary boundary need not itself
be 2-primary. Multiply by the odd part of its order first. -/
theorem primary_boundary_finite {R : Geom m} (hR : IsOfFinAddOrder R)
    (f : primaryZ m) (hf : f.val=boundary m R) : primaryClass m f=0 := by
  obtain ⟨k,hk,he⟩ := hR.exists_nsmul_eq_zero
  obtain ⟨j,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  rw [mul_smul] at he
  have hm : d • primaryClass m f=0 := by
    rw [← map_nsmul,primaryClass_zero]
    refine ⟨d • R,mem_primaryComponent.mpr ⟨j,he⟩,?_⟩
    rw [map_nsmul,←hf]
    rfl
  obtain ⟨l,hl⟩ := primary_member (primaryClass m f)
  have hdiv := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hm)
    (addOrderOf_dvd_of_nsmul_eq_zero hl)
  rw [((Nat.coprime_two_right.mpr hd).pow_right l).gcd_eq_one] at hdiv
  have hz := addOrderOf_nsmul_eq_zero (primaryClass m f)
  rwa [Nat.eq_one_of_dvd_one hdiv,one_smul] at hz

theorem LevelGraph.zero_iff [AddGroup.FG (Points m)] (h : LevelGraph n P x) :
    x=0 ↔ fraction n P=0 := by
  obtain ⟨R,f,hR,hf,rfl⟩ := h
  rw [fraction_zero_iff]
  constructor
  · intro he
    obtain ⟨T,hT,ht⟩ := (primaryClass_zero f).mp he
    obtain ⟨Q,hQ⟩ := rational_of_boundary (R:=R-T) (by rw [map_sub,ht,hf,sub_self])
    obtain ⟨l,hl⟩ := mem_primaryComponent.mp hT
    refine ⟨Q,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2^l,by positivity,?_⟩⟩
    apply extendPoint_inj
    rw [map_nsmul,map_sub,map_nsmul,hQ,smul_sub _ R T,hR,sub_sub_cancel,
      ←mul_smul,mul_comm,mul_smul,hl,smul_zero,map_zero]
  rintro ⟨Q,hQ⟩
  have hr : IsOfFinAddOrder (R-extendPoint m Q) := by
    apply IsOfFinAddOrder.of_nsmul (n:=(2:ℕ)^n) _ (by positivity)
    rw [smul_sub,hR,←map_nsmul,←map_sub]
    obtain ⟨d,hd,he⟩ := hQ.exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d,hd,by rw [←map_nsmul,he,map_zero]⟩
  exact primary_boundary_finite hr f (by rw [map_sub,boundary_base,sub_zero,hf])

end DotsCurve
#print axioms DotsCurve.geometric_div
#print axioms DotsCurve.level_exists
#print axioms DotsCurve.primary_boundary_finite
#print axioms DotsCurve.LevelGraph.zero_iff
