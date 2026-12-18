import DotsPairRestriction

/-! CP122. The restriction on genuine Selmer classes has trivial kernel.
The second global primitive must be primary, not just geometric. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer AddCommGroup
open scoped Classical
variable (D : System) (χ : Quad ℚ)

theorem restrict_apply (f : (D.paired χ).cycles) (σ : Γ ℚ) :
    (D.restrictHalf χ f).val σ = if χ σ = 1 then (f.val σ).1 else 0 := rfl

theorem restrict_boundary (f : (D.paired χ).cycles) (hz : (D.paired χ).cls f = 0) :
    D.hcls χ (D.restrictHalf χ f) = 0 := by
  obtain ⟨P,hp,hf⟩ := ((D.paired χ).cls_zero f).mp hz
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp hp
  refine (D.hcls_zero χ _).mpr ⟨P.1,mem_primaryComponent.mpr ⟨n,congrArg Prod.fst hn⟩,?_⟩
  funext σ
  rw [hdiff_apply,restrict_apply,←hf]
  by_cases h : χ σ = 1
  · rw [ite_eq_left h,ite_eq_left h]
    change _ = (pairOp (χ σ) (D.ρ σ) P - (show D.A × D.A from P)).1
    rw [pairOp,ite_eq_left h]
    rfl
  rw [ite_eq_right h,ite_eq_right h]

def shapiro : (D.paired χ).Sel →+ D.HSel χ :=
  QuotientAddGroup.lift _ ((D.hcls χ).comp (D.restrictHalf χ))
    (fun f h => D.restrict_boundary χ f ((QuotientAddGroup.eq_zero_iff f).mpr h))

theorem shapiro_cls (f : (D.paired χ).cycles) :
    D.shapiro χ ((D.paired χ).cls f) = D.hcls χ (D.restrictHalf χ f) := rfl

theorem shapiro_injective {s : Γ ℚ} (hs : χ s ≠ 1) : Function.Injective (D.shapiro χ) := by
  rw [injective_iff_map_eq_zero]
  intro u
  obtain ⟨f,rfl⟩ := (D.paired χ).cls_surj u
  rw [D.shapiro_cls,D.hcls_zero]
  rintro ⟨x,hx,he⟩
  let y := D.ρ s x - (f.val s).2
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp hx
  obtain ⟨k,hk⟩ := mem_primaryComponent.mp f.property.2.2.1
  have hx' (σ : Γ ℚ) (h : χ σ = 1) : (f.val σ).1 = D.ρ σ x - x := by
    have hh := congrFun he σ
    rw [hdiff_apply,restrict_apply,ite_eq_left h,ite_eq_left h] at hh
    exact hh.symm
  refine ((D.paired χ).cls_zero f).mpr
    ⟨(x,y),mem_primaryComponent.mpr ⟨n+k,?_⟩,funext fun σ => ?_⟩
  · have hm : (2:ℕ)^k • (f.val s).2 = 0 :=
      congrArg Prod.snd (show (2:ℕ)^k • f.val s = 0 from congrFun hk s)
    have hr : (2:ℕ)^(n+k) • x = 0 := by rw [pow_add,mul_comm,mul_smul,hn,smul_zero]
    exact Prod.ext hr (show (2:ℕ)^(n+k) • y = 0 by
      unfold y
      rw [smul_sub,←map_nsmul,hr,map_zero,pow_add,mul_smul,hm,smul_zero,sub_zero])
  exact (pair_primitive χ D.ρ (map_mul χ) D.mul f.val f.property.1 s hs x hx' σ).symm

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.restrict_boundary
#print axioms DotsCurve.Center.System.shapiro_injective
