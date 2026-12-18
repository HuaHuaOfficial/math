import DotsLayer

/-! The actual additive dyadic quotient ℚ₂/ℤ₂.  Its 2-primary property,
unique nonzero element of order two, and injectivity as an abelian group
are proved from the p-adic norm, residue approximation and Baer's criterion. -/
namespace DotsCurve

abbrev Dyadic := ℚ_[2] ⧸ (PadicInt.subring 2).toAddSubgroup

noncomputable def dyadicClass (x : ℚ_[2]) : Dyadic := QuotientAddGroup.mk x
noncomputable def halfClass : Dyadic := dyadicClass (1/2)

def TwoPrimary (S : Type*) [AddCommGroup S] : Prop :=
  ∀ x : S, ∃ n : ℕ, (2:ℕ)^n • x=0

theorem dyadic_zero (x : ℚ_[2]) : dyadicClass x=0 ↔ ‖x‖≤1 :=
  QuotientAddGroup.eq_zero_iff x

theorem dyadic_nsmul (n : ℕ) (x : ℚ_[2]) :
    n • dyadicClass x=dyadicClass (n*x) := by
  unfold dyadicClass
  rw [← QuotientAddGroup.mk_nsmul,nsmul_eq_mul]

theorem dyadic_two_norm : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p:=2))

theorem dyadic_primary : TwoPrimary Dyadic := by
  intro u
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ (by norm_num : (1:ℝ)<2)
  refine ⟨n,?_⟩
  change (2:ℕ)^n • dyadicClass x=0
  rw [dyadic_nsmul,dyadic_zero,Nat.cast_pow,Nat.cast_ofNat,norm_mul,norm_pow,
    dyadic_two_norm,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact hn.le

theorem halfClass_nonzero : halfClass≠0 := by
  rw [halfClass,ne_eq,dyadic_zero,norm_div,norm_one,dyadic_two_norm]
  norm_num

theorem halfClass_twice : halfClass+halfClass=0 := by
  rw [← two_smul ℕ,halfClass,dyadic_nsmul,dyadic_zero,Nat.cast_ofNat,
    show (2:ℚ_[2])*(1/2)=1 by norm_num,norm_one]

theorem dyadic_two_unique (u : Dyadic) (h : (2:ℕ) • u=0) :
    u=0 ∨ u=halfClass := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  change (2:ℕ) • dyadicClass x=0 at h
  rw [dyadic_nsmul,Nat.cast_ofNat,dyadic_zero] at h
  let a : ℤ_[2] := ⟨2*x,h⟩
  have ha : (a:ℚ_[2])=2*x := rfl
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 a)
  have hv := congrArg (fun z : ℤ_[2] => (z:ℚ_[2])) hy
  rw [PadicInt.coe_sub,ha,PadicInt.coe_natCast,pow_one,PadicInt.coe_mul,
    PadicInt.coe_natCast,Nat.cast_ofNat] at hv
  have he : dyadicClass x=dyadicClass ((a.appr 1:ℚ_[2])/2) := by
    rw [← sub_eq_zero]
    change dyadicClass (x-(a.appr 1:ℚ_[2])/2)=0
    rw [dyadic_zero,show x-(a.appr 1:ℚ_[2])/2=(y:ℚ_[2]) by linear_combination hv/2]
    exact y.property
  change dyadicClass x=0 ∨ dyadicClass x=halfClass
  rw [he]
  have hi := a.appr_lt 1
  rcases (show a.appr 1=0 ∨ a.appr 1=1 by omega) with hz|ho
  · left;rw [hz,Nat.cast_zero,zero_div,dyadic_zero,norm_zero];norm_num
  right;rw [ho,Nat.cast_one];rfl

theorem dyadic_injective : Module.Injective ℤ Dyadic := by
  let _ : DivisibleBy ℚ_[2] ℕ := AddGroup.divisibleByNatOfDivisibleByInt _
  let _ : DivisibleBy Dyadic ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact (Module.Baer.of_divisible _).injective

theorem dyadic_infinite : Infinite Dyadic := by
  refine ⟨fun h => ?_⟩
  let _ : DivisibleBy ℚ_[2] ℕ := AddGroup.divisibleByNatOfDivisibleByInt _
  have he := DivisibleBy.div_cancel (n:=Nat.card Dyadic) halfClass Nat.card_pos.ne'
  exact halfClass_nonzero (he.symm.trans card_nsmul_eq_zero')

end DotsCurve
#print axioms DotsCurve.dyadic_primary
#print axioms DotsCurve.halfClass_nonzero
#print axioms DotsCurve.halfClass_twice
#print axioms DotsCurve.dyadic_two_unique
#print axioms DotsCurve.dyadic_injective
#print axioms DotsCurve.dyadic_infinite
