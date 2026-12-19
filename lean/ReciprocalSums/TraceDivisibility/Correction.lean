import ReciprocalSums.TraceDivisibility.Odd

/-! Trace and anti-trace of actual points. The trace detects infinite
order at *any* dyadic depth, and the odd torsion correction never
changes a dyadic quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

omit hP in
lemma trace_fixed {τ : Γ ℚ} (ht : χ τ≠1) (P : Points (fieldParam χ m)) :
    ∃ T : Points m, base m T = overCut χ m P + act m τ (overCut χ m P) := by
  let R : overQuadratic m χ := ⟨overCut χ m P,(cut_points χ m _).mpr ⟨P,rfl⟩⟩
  apply (act_fixed _).mp
  intro σ
  change act m σ (R.val + act m τ R.val) = R.val + act m τ R.val
  rw [act_add,←act_mul]
  by_cases hu : χ σ=1
  · rw [R.property σ hu,coset_action R (σ:=σ*τ) (τ:=τ) (by rw [map_mul,hu,one_mul])]
  have he := (Int.units_eq_one_or (χ σ)).resolve_left hu
  have hf := (Int.units_eq_one_or (χ τ)).resolve_left ht
  rw [coset_action R (he.trans hf.symm),R.property (σ*τ) (by rw [map_mul,he,hf];simp),add_comm]

omit hP in
lemma trace_mul {τ : Γ ℚ} {P : Points (fieldParam χ m)} {T : Points m}
    (hT : base m T = overCut χ m P + act m τ (overCut χ m P))
    {d : ℕ} (hd : d • P ∈ (extend χ m).range) :
    d • extend χ m T = (2:ℕ) • d • P := by
  obtain ⟨U,hU⟩ := hd
  have hf : actHom m τ (d • overCut χ m P)=d • overCut χ m P := by
    rw [←map_nsmul,← hU,over_extend]
    exact ((act_fixed _).mpr ⟨U,rfl⟩) τ
  apply over_inj
  rw [map_nsmul,over_extend,hT,smul_add,map_nsmul,map_nsmul,two_nsmul]
  exact congrArg (fun w => d • overCut χ m P + w) ((map_nsmul (actHom m τ) d _).symm.trans hf)

theorem odd_correction (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {τ : Γ ℚ} (ht : χ τ≠1) (P : Points (fieldParam χ m)) :
    ∃ (T : Points m) (V : Points (fieldParam χ m)) (d : ℕ),
      P=extend χ m T+V ∧ Odd d ∧ d • V=0 ∧
      act m τ (overCut χ m V)= -overCut χ m V := by
  obtain ⟨d,ho,hd'⟩ := odd_multiple s h hd P
  obtain ⟨S,hS⟩ := trace_fixed ht P
  have htr := trace_mul hS hd'
  obtain ⟨U,hU⟩ := hd'
  obtain ⟨k,hk⟩ := ho
  let T := U - k • S
  let V := P-extend χ m T
  have hV : V = k • (extend χ m S-(2:ℕ) • P) := by
    unfold V T
    rw [map_sub,map_nsmul,hU,hk,add_smul,one_smul,mul_smul,smul_sub,smul_comm k (2:ℕ)]
    abel
  refine ⟨T,V,d,?_,⟨k,hk⟩,?_,?_⟩
  · unfold V
    abel
  · rw [hV,smul_comm d k,smul_sub,htr,smul_comm d (2:ℕ),sub_self,smul_zero]
  have hh : actHom m τ (actHom m τ (overCut χ m P))=overCut χ m P := by
    change act m τ (act m τ (overCut χ m P))=_
    rw [←act_mul]
    have hf := (Int.units_eq_one_or (χ τ)).resolve_left ht
    exact ((cut_points χ m _).mpr ⟨P,rfl⟩ : overCut χ m P ∈ overQuadratic m χ) (τ*τ)
      (by rw [map_mul,hf];simp)
  change actHom m τ (overCut χ m V)=_
  rw [hV,map_nsmul (overCut χ m),map_sub (overCut χ m),over_extend,hS,map_nsmul (overCut χ m)]
  rw [show act m τ (overCut χ m P)=actHom m τ (overCut χ m P) from rfl]
  rw [map_nsmul,map_sub,map_add,hh,map_nsmul,←smul_neg]
  congr 1
  abel

end ReciprocalSums.TraceDivisibility
