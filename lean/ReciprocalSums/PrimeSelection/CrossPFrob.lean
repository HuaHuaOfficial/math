import ReciprocalSums.PrimeSelection.CrossPGovern
import ReciprocalSums.Arithmetic.CycloConj
import ReciprocalSums.Arithmetic.CycloResidue
import ReciprocalSums.Frobenius.FrobOld
import ReciprocalSums.Frobenius.FrobLift

/-! Realizing the central bit without requiring an equidistribution
theorem. Any odd power of the specified element has the same readout. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols ReciprocalSums.Frobenius ReciprocalSums.Arithmetic.Twisted
open NumberField Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

def Positive (a : Mark) : Prop :=
  (∃ x : ℚ, 0<x ∧ Cuts x a.1) ∧ (∃ y : ℚ, 0<y ∧ Cuts y a.2)

variable {a c : Mark} {h : G → Scalar} {ζ : Ω ℚ} {M p : ℕ}

theorem Positive.fixed (ha : Positive a) {g : G}
    (hg : ∀ (x : ℚ) (y : Ω ℚ), 0<x → y^2=ι ℚ x → g y=y) : code a g=0 := by
  have hz (χ : Quad ℚ) (hc : ∃ x : ℚ, 0<x ∧ Cuts x χ) : bits χ g=0 := by
    obtain ⟨x,hx,y,hy,he,he'⟩ := hc
    have hs : χ g=1 := by
      apply sign_inj (Ω ℚ)
      rw [sign_one]
      exact mul_right_cancel₀ hy ((he' g).symm.trans ((hg x y hx he).trans (one_mul y).symm))
    simp [bits,hs]
  exact Prod.ext (hz _ ha.1) (hz _ ha.2)

theorem Governs.flip (hh : Governs a c h) (hp : Crossed a c) :
    ∃ κ : G, h κ=1 ∧ code a κ=0 ∧ code c κ=0 ∧
      ∀ z : Ω ℚ, IsOfFinOrder z → κ z=z := by
  obtain ⟨g,j,hk⟩ := hh.turn hp
  refine ⟨g*j*(j*g)⁻¹,hk,?_,?_,?_⟩
  · rw [code_mul,code_inv,code_mul,code_mul];abel
  · rw [code_mul,code_inv,code_mul,code_mul];abel
  intro z hz
  rw [show g*j*(j*g)⁻¹=switch g⁻¹ j⁻¹ by unfold switch;group]
  exact switch_root_of_unity _ _ hz

theorem Governs.target (hh : Governs a c h) (ha : Positive a)
    (hc : Positive c) (hp : Crossed a c) (hm : 0<M) (hz : IsPrimitiveRoot ζ (16*M)) :
    ∃ ρ : G, code a ρ=0 ∧ code c ρ=0 ∧ h ρ=1 ∧ ρ ζ=ζ^(8*M-1) := by
  obtain ⟨γ,hγ,he⟩ := cyclo_lift hm hz
  have h₁ := ha.fixed hγ
  have h₂ := hc.fixed hγ
  rcases bit_dichotomy (h γ) with hu|hu
  · obtain ⟨κ,hk,h₃,h₄,h₅⟩ := hh.flip hp
    refine ⟨γ*κ,by rw [code_mul,h₁,h₃,add_zero],by rw [code_mul,h₂,h₄,add_zero],?_,?_⟩
    · rw [hh.prod,hu,hk,plane,h₂,h₃]
      simp [br]
    · rw [AlgEquiv.mul_apply,h₅ ζ (hz.isOfFinOrder (by omega)),he]
  exact ⟨γ,h₁,h₂,hu,he⟩

private theorem frob_mod (hm : Odd M) (hl : 16*M<p) (hz : IsPrimitiveRoot ζ (16*M))
    {g : G} (hg : AbsoluteFrob p g) (he : g ζ=ζ^(8*M-1)) :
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

theorem Governs.realize (hh : Governs a c h) (ha : Positive a)
    (hc : Positive c) (hp : Crossed a c) (T : ℕ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (g : G), T<ℓ ∧ ℓ%16=7 ∧
      (∀ q : ℕ, ∀ [Fact q.Prime], q≤T → IsSquare (-(ℓ:ℚ_[q]))) ∧
      AbsoluteFrob ℓ g ∧ code a g=0 ∧ code c g=0 ∧ h g=1 := by
  let N := oddModulus T
  have ho : Odd N := odd_modulus T
  have hn : 0<N := by have := Nat.odd_iff.mp ho;omega
  let _ : NeZero (16*N) := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ) (16*N)
  obtain ⟨ρ,ha₀,hc₀,hh₀,hρ⟩ := hh.target ha hc hp hn hz
  have e : (ρ^2) z=z := by
    rw [sq,AlgEquiv.mul_apply,hρ,map_pow,hρ,←pow_mul,←sq,(cyclo_exponent hn).2,
      pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one,pow_one]
  have odd (i : ℕ) : code a (ρ^(2*i+1))=0 ∧ code c (ρ^(2*i+1))=0 ∧
      h (ρ^(2*i+1))=1 ∧ (ρ^(2*i+1)) z=z^(8*N-1) := by
    induction i with
    | zero => simpa using And.intro ha₀ (And.intro hc₀ (And.intro hh₀ hρ))
    | succ i ih =>
      rw [show 2*i.succ+1=2*i+1+2 by omega,pow_add]
      have hu (m : Mark) (hm : code m ρ=0) : code m (ρ^2)=0 := by
        rw [sq,code_mul,hm,add_zero]
      have ht : h (ρ^2)=0 := by
        rw [sq,hh.prod,twice,plane,hc₀,ha₀]
        simp [br]
      refine ⟨by rw [code_mul,ih.1,hu a ha₀,add_zero],
        by rw [code_mul,ih.2.1,hu c hc₀,add_zero],?_,?_⟩
      · rw [hh.prod,ih.2.2.1,ht,plane,ih.2.1,hu a ha₀];simp [br]
      · rw [AlgEquiv.mul_apply,e,ih.2.2.2]
  let S : Set G := {g | code a g=0 ∧ code c g=0 ∧ h g=0 ∧ g z=z}
  have hs : S∈𝓝 (1:G) := by
    have hz' : ∀ᶠ g : G in 𝓝 1, g z=z :=
      (stabilizer_isOpen_of_isIntegral (K:=ℚ) z).mem_nhds (MulAction.stabilizer G z).one_mem
    filter_upwards [code_loc a 1,code_loc c 1,hh.lc 1,hz'] with g ea ec eh ez
    exact ⟨ea.trans (code_one a),ec.trans (code_one c),eh.trans hh.one,ez⟩
  obtain ⟨ℓ,hℓ,hL,g,i,hf,hr⟩ := absolute_frob ρ (T+16*N) hs
  let u := (ρ^(2*i+1))⁻¹*g
  have hu : u∈S := hr
  have ed : g=ρ^(2*i+1)*u := (mul_inv_cancel_left _ _).symm
  obtain ⟨ra,rc,rh,rz⟩ := odd i
  have ge : g z=z^(8*N-1) := by rw [ed,AlgEquiv.mul_apply,hu.2.2.2,rz]
  obtain ⟨hv,hw⟩ := frob_mod ho (by omega : 16*N<ℓ) hz hf ge
  refine ⟨ℓ,⟨hℓ⟩,g,by omega,hv,fun q _ hq => old_splitting hv hw hq,hf,?_,?_,?_⟩
  · rw [ed,code_mul,ra,hu.1,add_zero]
  · rw [ed,code_mul,rc,hu.2.1,add_zero]
  rw [ed,hh.prod,rh,hu.2.2.1,plane,rc,hu.1]
  simp [br]

end ReciprocalSums.CrossPrime.Govern
