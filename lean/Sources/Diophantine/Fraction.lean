import DotsTensor

/-! Canonical dyadic denominator representatives. On finitely generated
abelian groups a tensor x ⊗ [1/2ⁿ] vanishes exactly when x is divisible by
2ⁿ modulo torsion. No torsion subgroup splitting is chosen. -/
noncomputable section
namespace DotsCurve
open AddCommGroup TensorProduct
open scoped TensorProduct

def denominator (n : ℕ) : Dyadic := dyadicClass (1/(2:ℚ_[2])^n)

theorem denominator_shift (n k : ℕ) :
    (2:ℕ)^k • denominator (n+k) = denominator n := by
  rw [denominator,dyadic_nsmul,Nat.cast_pow,Nat.cast_ofNat,pow_add,denominator]
  congr 1
  field_simp

theorem denominator_killed (n : ℕ) : (2:ℕ)^n • denominator n=0 := by
  have h := denominator_shift 0 n
  rw [zero_add] at h
  rw [h,denominator,pow_zero,div_one,dyadic_zero,norm_one]

theorem denominator_dvd (n : ℕ) (z : ℤ) :
    z • denominator n=0 ↔ (2:ℤ)^n ∣ z := by
  change z • (QuotientAddGroup.mk (1/(2:ℚ_[2])^n) : Dyadic)=0 ↔ _
  rw [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul,mul_one_div]
  change dyadicClass ((z:ℚ_[2])/2^n)=0 ↔ _
  rw [dyadic_zero,norm_div,div_le_one (by rw [norm_pow,dyadic_two_norm]; positivity),norm_pow,dyadic_two_norm,
    inv_pow,← zpow_natCast,← zpow_neg]
  simpa using (Padic.norm_int_le_pow_iff_dvd (p:=2) z n)

theorem denominator_repr (u : Dyadic) :
    ∃ n j : ℕ, u=j • denominator n := by
  obtain ⟨n,hn⟩ := dyadic_primary u
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  change (2:ℕ)^n • dyadicClass x=0 at hn
  rw [dyadic_nsmul,Nat.cast_pow,Nat.cast_ofNat,dyadic_zero] at hn
  let a : ℤ_[2] := ⟨2^n*x,hn⟩
  have ha : (a:ℚ_[2])=2^n*x := rfl
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  have hv := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) hy
  rw [PadicInt.coe_sub,ha,PadicInt.coe_natCast,PadicInt.coe_mul,PadicInt.coe_pow,
    PadicInt.coe_natCast,Nat.cast_ofNat] at hv
  refine ⟨n,a.appr n,?_⟩
  rw [denominator,dyadic_nsmul,mul_one_div,← sub_eq_zero]
  change dyadicClass (x-(a.appr n:ℚ_[2])/2^n)=0
  have h : x-(a.appr n:ℚ_[2])/2^n=(y:ℚ_[2]) := by
    field_simp
    linear_combination hv
  rw [dyadic_zero,h]
  exact y.property

variable {G : Type} [AddCommGroup G]

def fraction (n : ℕ) (x : G) : FreeTensor G := x ⊗ₜ[ℤ] denominator n

theorem fraction_add (n : ℕ) (x y : G) :
    fraction n (x+y)=fraction n x+fraction n y := add_tmul _ _ _

theorem fraction_sub (n : ℕ) (x y : G) :
    fraction n (x-y)=fraction n x-fraction n y := sub_tmul _ _ _

theorem fraction_shift (n k : ℕ) (x : G) :
    fraction (n+k) ((2:ℕ)^k • x)=fraction n x := by
  rw [fraction,smul_tmul,denominator_shift];rfl

theorem fraction_repr (t : FreeTensor G) : ∃ n x, t=fraction n x := by
  induction t using TensorProduct.inductionOn with
  | tmul x u =>
    obtain ⟨n,j,rfl⟩ := denominator_repr u
    exact ⟨n,j • x,(smul_tmul _ _ _).symm⟩
  | add t v ht hv =>
    obtain ⟨n,x,rfl⟩ := ht
    obtain ⟨k,y,rfl⟩ := hv
    refine ⟨n+k,2^k • x + (2:ℕ)^n • y,?_⟩
    rw [fraction_add,fraction_shift,add_comm n k,fraction_shift]

theorem fraction_zero_iff [AddGroup.FG G] (n : ℕ) (x : G) :
    fraction n x=0 ↔ ∃ y : G, IsOfFinAddOrder (x-(2:ℕ)^n • y) := by
  constructor
  · intro h
    have hx := congrArg (tensorEquiv G) h
    rw [fraction,tensorEquiv_tmul,map_zero] at hx
    let q := QuotientAddGroup.mk' (torsion G)
    have hq (i : Fin (Module.finrank ℤ G)) :
        ∃ z : ℤ, freeCoordinates G (q x) i=(2:ℤ)^n*z :=
      (denominator_dvd n _).mp (congrFun hx i)
    choose f hf using hq
    obtain ⟨y,hy⟩ := QuotientAddGroup.mk'_surjective (torsion G) ((freeCoordinates G).symm f)
    refine ⟨y,(mem_torsion _).mp ?_⟩
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q (x-(2:ℕ)^n • y)=0
    rw [map_sub,map_nsmul,sub_eq_zero]
    apply (freeCoordinates G).injective
    rw [map_nsmul,show q y=(freeCoordinates G).symm f from hy,LinearEquiv.apply_symm_apply]
    funext i
    rw [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,hf]
  rintro ⟨y,hy⟩
  have h : fraction n (x-(2:ℕ)^n • y)=0 := kill_torsion hy _
  rw [fraction_sub,sub_eq_zero] at h
  rw [h,fraction,smul_tmul,denominator_killed,tmul_zero]

end DotsCurve
#print axioms DotsCurve.denominator_dvd
#print axioms DotsCurve.denominator_repr
#print axioms DotsCurve.fraction_repr
#print axioms DotsCurve.fraction_zero_iff
