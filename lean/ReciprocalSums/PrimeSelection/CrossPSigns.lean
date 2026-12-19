import ReciprocalSums.PrimeSelection.CrossPStrong

/-! Realize all signed radicals over Q(sqrt(2)) and the nonabelian
governing bit on the very same Frobenius. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols ReciprocalSums.Frobenius ReciprocalSums.Arithmetic.Twisted
open NumberField Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1450000

section
variable {ζ : Ω ℚ} {M p : ℕ}
private theorem signed_mod (hm : Odd M) (hl : 16*M<p) (hz : IsPrimitiveRoot ζ (16*M))
    {g : (Γ ℚ)} (hg : AbsoluteFrob p g) (he : g ζ=ζ^(8*M-1)) :
    p%16=7 ∧ M∣p+1 := by
  have hn : 0<16*M := by have := Nat.odd_iff.mp hm;omega
  obtain ⟨Q,hQ,hp,hf⟩ := hg
  let _ : Q.IsPrime := hQ
  let _ : CharP (ZI ⧸ Q) p := hp
  let f := algebraMap (ZI ⧸ Q) (FractionRing (ZI ⧸ Q))
  let φ := f.comp (Ideal.Quotient.mk Q)
  have hn' : ((16*M:ℕ):FractionRing (ZI ⧸ Q))≠0 := by
    intro heq
    have hv : ((16*M:ℕ):ZI ⧸ Q)=0 :=
      IsFractionRing.injective (ZI ⧸ Q) (FractionRing (ZI ⧸ Q))
        (by rw [map_natCast,heq,map_zero])
    exact (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ p _).mp hv)).not_gt hl
  let z : ZI := ⟨ζ,hz.isIntegral hn⟩
  have hprim : IsPrimitiveRoot z (16*M) :=
    IsPrimitiveRoot.of_map_of_injective (f:=algebraMap ZI AA) hz RingOfIntegers.coe_injective
  apply cyclo_congruence (p:=p) hm (reduce_primitive φ hn' hprim)
  have ht : g • z=z^(8*M-1) := by
    apply RingOfIntegers.ext
    exact he
  rw [←map_pow,←ht]
  change f (Ideal.Quotient.mk Q (g • z))=(f (Ideal.Quotient.mk Q z))^p
  rw [hf,map_pow]

end

private theorem stable_near (x:Ω ℚ) : ∀ᶠ g:Γ ℚ in 𝓝 1, g x=x :=
  (stabilizer_isOpen_of_isIntegral (K:=ℚ) x).mem_nhds (MulAction.stabilizer (Γ ℚ) x).one_mem

theorem Governs.frob_signs {a c : Mark} {h : Γ ℚ → Scalar}
    (hh : Governs a c h) (hp : StrongCross a c)
    {I : Type} [Finite I] {M : ℕ} (hm : Odd M)
    {ζ z : Ω ℚ} (hζ : IsPrimitiveRoot ζ (16*M)) (hz : z^2=2)
    {u : I → Ω ℚ} {d e χ : I → ℤ}
    (hu : ∀i, (u i)^2 = (d i:Ω ℚ)+(e i:Ω ℚ)*z) (hs : ∀i, χ i=1 ∨ χ i= -1)
    (ρ : Γ ℚ) (hρa : code a ρ=0) (hρc : code c ρ=0)
    (hρ : ρ ζ=ζ^(8*M-1)) (hρz : ρ z=z) (hρu : ∀i, ρ (u i)=(χ i:Ω ℚ)*u i)
    (T : ℕ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (g:Γ ℚ), T<ℓ ∧ ℓ%16=7 ∧ M∣ℓ+1 ∧
      AbsoluteFrob ℓ g ∧ code a g=0 ∧ code c g=0 ∧ h g=1 ∧
      g z=z ∧ ∀i, g (u i)=(χ i:Ω ℚ)*u i := by
  have hn : 0<M := by have := Nat.odd_iff.mp hm;omega
  have hit : ∃ γ:Γ ℚ, code a γ=0 ∧ code c γ=0 ∧ h γ=1 ∧
      γ ζ=ζ^(8*M-1) ∧ γ z=z ∧ ∀i, γ (u i)=(χ i:Ω ℚ)*u i := by
    rcases bit_dichotomy (h ρ) with ht|ht
    · obtain ⟨κ,hk,ha,hc,htor,hz',hfix⟩ := hh.center hp hz
      refine ⟨ρ*κ,by rw [code_mul,hρa,ha,add_zero],by rw [code_mul,hρc,hc,add_zero],
        ?_,?_,?_,?_⟩
      · rw [hh.prod,ht,hk,plane,hρc,ha]; simp [br]
      · rw [AlgEquiv.mul_apply,htor ζ (hζ.isOfFinOrder (by omega)),hρ]
      · rw [AlgEquiv.mul_apply,hz',hρz]
      intro i
      rw [AlgEquiv.mul_apply,hfix _ _ _ (hu i),hρu]
    exact ⟨ρ,hρa,hρc,ht,hρ,hρz,hρu⟩
  obtain ⟨γ,ha,hc,ht,hcy,hg,hr⟩ := hit
  have ez : (γ^2) ζ=ζ := by
    rw [sq,AlgEquiv.mul_apply,hcy,map_pow,hcy,←pow_mul,←sq,(cyclo_exponent hn).2,
      pow_add,pow_mul,hζ.pow_eq_one,one_pow,mul_one,pow_one]
  have eu (i:I) : (γ^2) (u i)=u i := by
    rw [sq,AlgEquiv.mul_apply,hr,map_mul,map_intCast,hr]
    rcases hs i with hχ|hχ <;> simp [hχ]
  have odd (j:ℕ) : code a (γ^(2*j+1))=0 ∧ code c (γ^(2*j+1))=0 ∧
      h (γ^(2*j+1))=1 ∧ (γ^(2*j+1)) ζ=ζ^(8*M-1) ∧
      (γ^(2*j+1)) z=z ∧ ∀i, (γ^(2*j+1)) (u i)=(χ i:Ω ℚ)*u i := by
    induction j with
    | zero => simpa using And.intro ha (And.intro hc (And.intro ht
        (And.intro hcy (And.intro hg hr))))
    | succ j ih =>
      rw [show 2*j.succ+1=2*j+1+2 by omega,pow_add]
      have hzero (m : Mark) (hm : code m γ=0) : code m (γ^2)=0 := by
        rw [sq,code_mul,hm,add_zero]
      have ht' : h (γ^2)=0 := by
        rw [sq,hh.prod,twice,plane,hc,ha]
        simp [br]
      obtain ⟨ia,ic,it,icy,ig,ir⟩ := ih
      refine ⟨by rw [code_mul,ia,hzero a ha,add_zero],
        by rw [code_mul,ic,hzero c hc,add_zero],?_,?_,?_,?_⟩
      · rw [hh.prod,it,ht',plane,ic,hzero a ha];simp [br]
      · rw [AlgEquiv.mul_apply,ez,icy]
      · rw [AlgEquiv.mul_apply,show (γ^2) z=z by rw [sq,AlgEquiv.mul_apply,hg,hg],ig]
      intro i
      rw [AlgEquiv.mul_apply,eu,ir]
  let S : Set (Γ ℚ) := {g | code a g=0 ∧ code c g=0 ∧ h g=0 ∧ g ζ=ζ ∧
    g z=z ∧ ∀i, g (u i)=u i}
  have hs' : S∈𝓝 (1:Γ ℚ) := by
    have hU : ∀ᶠ g:Γ ℚ in 𝓝 1, ∀i, g (u i)=u i :=
      eventually_all.mpr (fun i => stable_near (u i))
    filter_upwards [code_loc a 1,code_loc c 1,hh.lc 1,stable_near ζ,stable_near z,hU]
      with g ea ec eh ey ex eU
    exact ⟨ea.trans (code_one a),ec.trans (code_one c),eh.trans hh.one,ey,ex,eU⟩
  obtain ⟨ℓ,hℓ,hL,g,j,hf,hj⟩ := absolute_frob γ (T+16*M) hs'
  let v := (γ^(2*j+1))⁻¹*g
  have hv : v∈S := hj
  have ed : g=γ^(2*j+1)*v := (mul_inv_cancel_left _ _).symm
  obtain ⟨ra,rc,rh,ry,rz,ru⟩ := odd j
  obtain ⟨va,vc,vh,vy,vz,vu⟩ := hv
  have ge : g ζ=ζ^(8*M-1) := by rw [ed,AlgEquiv.mul_apply,vy,ry]
  obtain ⟨h7,hM⟩ := signed_mod hm (by omega : 16*M<ℓ) hζ hf ge
  refine ⟨ℓ,⟨hℓ⟩,g,by omega,h7,hM,hf,?_,?_,?_,?_,?_⟩
  · rw [ed,code_mul,ra,va,add_zero]
  · rw [ed,code_mul,rc,vc,add_zero]
  · rw [ed,hh.prod,rh,vh,plane,rc,va];simp [br]
  · rw [ed,AlgEquiv.mul_apply,vz,rz]
  intro i
  rw [ed,AlgEquiv.mul_apply,vu,ru]

end ReciprocalSums.CrossPrime.Govern
