import DotsCTLocalTate
import DotsCTFourLog

/-!
# The true local Kummer-to-log comparison on the split sample

No continuity of an abstract map on Q₂-valued points is assumed.  Evaluate
the integral Tate module on actual dyadic denominators.  Equality there
forces equality of logarithms modulo a bounded multiple of 2^n.  We obtain
a linear isomorphism after tensoring and a commutative square for every
rational point at once.  Nothing says an arbitrary Selmer class comes from
a rational point.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCT.LocalTwo
open DotsCurve DotsCurve.Center AstraSelmer AddCommGroup Module Filter
open scoped Classical TensorProduct Topology
local notation "F" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:F} {L:Points m →+ F} {K:ℕ} {ε d:ℚ}

theorem one_term (hm:m≠0) (hl:m≠1) (P:Points m) :
    linePoint hm hl P (dyadicModuleEquiv (denominator 1))=pull hm hl P := by
  obtain ⟨R,f,hR,hf,hx⟩ := line_term hm hl P 1
  rw [pow_one,two_smul] at hR
  exact Graph.unique ⟨R,f,hR,hf,hx⟩ (pulled hm hl P)

theorem exists_odd (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    ∃ P:Points m, pull hm hl P≠0 := by
  by_contra h
  have he : (pull hm hl).range=⊥ := by
    refine bot_unique ?_
    rintro _ ⟨P,rfl⟩
    exact not_not.mp (fun hn => h ⟨P,hn⟩)
  have h₂ := two_class hm hl h4
  rw [←pull_range hm hl,he] at h₂
  simp at h₂

theorem line_integral (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    {P:Points m} (hp:pull hm hl P≠0) :
    ∃ e:Tate (image m) ≃ₗ[O] O, e (linePoint hm hl P)=1 := by
  obtain ⟨hf,hr⟩ := local_tate hm hl h4
  let _ := tate_regular (S:=image m)
  let e : Tate (image m) ≃ₗ[O] O :=
    LinearEquiv.ofFinrankEq _ _ (hr.trans (finrank_self O).symm)
  have hu : IsUnit (e (linePoint hm hl P)) := by
    by_contra hn
    obtain ⟨b,hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    have he : linePoint hm hl P=(2:ℕ) • e.symm b := by
      apply e.injective
      rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul]
      exact hb
    apply hp
    rw [←one_term hm hl,he]
    change (2:ℕ) • e.symm b (dyadicModuleEquiv (denominator 1))=0
    have h₂ := denominator_killed 1
    rw [pow_one] at h₂
    rw [←map_nsmul,←map_nsmul,h₂,map_zero,map_zero]
  obtain ⟨u,hu⟩ := hu
  refine ⟨e.trans (LinearEquiv.smulOfUnit u⁻¹),?_⟩
  change (↑u⁻¹:O) * e (linePoint hm hl P)=1
  rw [←hu,Units.inv_mul]

theorem IsQLog.linear (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (hL:IsQLog L) {P Q:Points m} {a:O} (he:linePoint hm hl Q=a • linePoint hm hl P) :
    L Q=(a:F)*L P := by
  have bound (n:ℕ) : ‖L Q-(a:F)*L P‖≤(1/2:ℝ)^n*2 := by
    let z := dyadicModuleEquiv (denominator n)
    have hz : (2:ℕ)^n • z=0 := by
      rw [show z=dyadicModuleEquiv (denominator n) from rfl,←map_nsmul,denominator_killed,map_zero]
    have hz' : (2:ℕ)^n • linePoint hm hl P z=0 := by rw [←map_nsmul,hz,map_zero]
    have hx : linePoint hm hl (Q-a.appr n • P) z=0 := by
      rw [map_sub,map_nsmul,he]
      change a • linePoint hm hl P z-a.appr n • linePoint hm hl P z=0
      rw [smul_at a hz',sub_self]
    obtain ⟨T,hT⟩ := (Term.zero_iff hm hl h4 (line_term hm hl (Q-a.appr n • P) n)).mp hx
    have ht := ((hL.norm hm hl h4 _).2.2).mpr hT
    rw [map_sub,map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat] at ht
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (a.appr_spec n)
    have he' := congrArg (fun w:O=>(w:F)) hb
    rw [PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_mul,PadicInt.coe_pow,
      PadicInt.coe_natCast,Nat.cast_ofNat] at he'
    have ha : L Q-(a:F)*L P=(2:F)^n*(L T+ -((b:F)*L P)) := by
      linear_combination ht - L P*he'
    rw [ha,norm_mul,norm_pow,FiveTermTwo.norm_two]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Padic.nonarchimedean _ _).trans (max_le (hL.norm hm hl h4 T).2.1 ?_)
    rw [norm_neg,norm_mul,PadicInt.norm_coe]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one b)).trans
      (hL.norm hm hl h4 P).2.1
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hlim : Tendsto (fun n:ℕ=>(1/2:ℝ)^n*2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num)).mul_const 2
  exact ge_of_tendsto hlim (Eventually.of_forall bound)

theorem log_bridge (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) (hL:IsQLog L) :
    ∃ j:RationalTate F (image m) ≃ₗ[F] F,
       ∀ P:Points m, j ((1:F) ⊗ₜ[O] linePoint hm hl P)=L P := by
  obtain ⟨P,hp⟩ := exists_odd hm hl h4
  have hlp : L P ≠ 0 := by
    intro h
    apply hp
    rw [←AddMonoidHom.mem_ker,pull_ker hm hl h4]
    exact AddSubgroup.mem_sup_left ((hL.norm hm hl h4 P).2.2.mp h)
  obtain ⟨e,he⟩ := line_integral hm hl h4 hp
  let j : RationalTate F (image m) ≃ₗ[F] F := (e.baseChange O F _ _).trans
    (TensorProduct.AlgebraTensorModule.rid O F F)
  refine ⟨j.trans (LinearEquiv.smulOfNeZero F F (L P) hlp),fun Q=>?_⟩
  let a := e (linePoint hm hl Q)
  have ha : linePoint hm hl Q=a • linePoint hm hl P := by
    apply e.injective
    rw [map_smul,he,smul_eq_mul,mul_one]
  have ha' : j ((1:F) ⊗ₜ[O] linePoint hm hl Q)=(a:F) := by
    change a • (1:F)=(a:F)
    rw [Algebra.smul_def,mul_one]
    rfl
  change L P * j ((1:F) ⊗ₜ[O] linePoint hm hl Q)=L Q
  rw [ha',mul_comm]
  exact (hL.linear hm hl h4 ha).symm

theorem sample_log_square [AddGroup.FG (Points d)] (s:Sample K ε d)
    (hd:d≠0) (hd':d≠1) :
    ∃ (L:Points (d:F) →+ F) (j:RationalTate F (image (d:F)) ≃ₗ[F] F),
      IsQLog L ∧ (∀ P, ‖L P‖≤2 ∧ (L P=0 ↔ (4:ℕ) • P=0)) ∧
      (∀ P:Points d, j (rationalMap F (locate d) (pointClass hd hd' F P))=L (atTwo d P)) ∧
      (∀ P:Points d, rationalMap F (locate d) (pointClass hd hd' F P)=0 ↔
        (4:ℕ) • P=0) := by
  obtain ⟨hm,hl,h4⟩ := data s
  obtain ⟨L,hL,hP⟩ := sample_qlog s
  obtain ⟨j,hj⟩ := log_bridge hm hl h4 hL
  have ht (P:Points d) :
      j (rationalMap F (locate d) (pointClass hd hd' F P))=L (atTwo d P) := by
    rw [scalar_square F hd hd' hm hl,hj]
  refine ⟨L,j,hL,hP,ht,?_⟩
  intro P
  have he (x:RationalTate F (image (d:F))) : x=0 ↔ j x=0 :=
    ⟨fun hz=>by rw [hz,map_zero],fun hz=>j.injective (hz.trans (map_zero j).symm)⟩
  rw [he,ht,(hP _).2,←map_nsmul]
  have hi : Function.Injective (atTwo d) := onPoints_injective (Rat.castHom F) rfl
  exact ⟨fun hz=>hi (hz.trans (map_zero _).symm),fun hz=>by rw [hz,map_zero]⟩

theorem detection (s:Sample K ε d) {L:Points (d:F) →+ F} (hL:IsQLog L) :
    HasNegativeX d ↔ ∃ P:Points d, L (atTwo d P)≠0 := by
  obtain ⟨hm,hl,h4⟩ := data s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha,hb,_⟩ := s.gates
  rw [ha,hb]
  have hi : Function.Injective (atTwo d) := onPoints_injective (Rat.castHom F) rfl
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨P,fun he=>hP ?_⟩
    have ht := ((hL.norm hm hl h4 _).2.2).mp he
    rw [← map_nsmul] at ht
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4,by decide,hi (ht.trans (map_zero _).symm)⟩
  rintro ⟨P,hP⟩
  refine ⟨P,fun h=>hP ?_⟩
  obtain ⟨k,hk,hk'⟩ := h.exists_nsmul_eq_zero
  have hz := congrArg (L.comp (atTwo d)) hk'
  rw [map_nsmul,nsmul_eq_mul,map_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hk.ne')

end DotsCT.LocalTwo
#print axioms DotsCT.LocalTwo.exists_odd
#print axioms DotsCT.LocalTwo.line_integral
#print axioms DotsCT.LocalTwo.IsQLog.linear
#print axioms DotsCT.LocalTwo.log_bridge
#print axioms DotsCT.LocalTwo.sample_log_square
#print axioms DotsCT.LocalTwo.detection
end