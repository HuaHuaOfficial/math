import ReciprocalSums.Frobenius.InertiaRoots
import ReciprocalSums.Diophantine.RelativeKummer
import ReciprocalSums.Diophantine.Parity

/-! Every actual continuous quadratic character over Q has a signed squarefree
integer representative and a genuine integral radical in the same closure. -/
noncomputable section
open scoped Classical NumberField Topology
namespace G5.RootChar
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower Filter

abbrev BitChar := GI →* Multiplicative (ZMod 2)

def Represents (φ : BitChar) (n : ℤ) (r : ZI) : Prop :=
  r^2=(n:ZI) ∧ ∀ σ : GI, φ σ=1 ↔ σ • r=r

theorem exists_int_root (n : ℤ) : ∃ r : ZI,r^2=(n:ZI) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (n:AA) (by decide : 0<2)
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0<2)
    (hx.symm ▸ (n:ZI).property)
  exact ⟨⟨x,hi⟩,Subtype.ext hx⟩

theorem representative (φ : BitChar) (hφ : Continuous φ) :
    ∃ n : ℤ,n≠0 ∧ Squarefree n.natAbs ∧ ∃ r : ZI,Represents φ n r := by
  let q : Γ ℚ → ZMod 2 := fun σ ↦ (φ σ).toAdd
  have hq : CharOn ⊤ q := by
    constructor
    · intro σ
      have h : ∀ᶠ τ in 𝓝 σ, φ τ=φ σ := hφ.continuousAt.eventually
        ((isOpen_discrete ({φ σ}:Set (Multiplicative (ZMod 2)))).eventually_mem
          (Set.mem_singleton _))
      filter_upwards [h] with τ hτ
      exact congrArg Multiplicative.toAdd hτ
    · intro σ _ τ _
      change (φ (σ*τ)).toAdd=(φ σ).toAdd+(φ τ).toAdd
      rw [map_mul]
      rfl
  obtain ⟨x,hx⟩ := char_eigen (H:=⊤) (by simp) hq
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) (x^2)).mpr
    (fun σ ↦ eigen_square hx σ (Subgroup.mem_top _))
  have ha0 : a≠0 := by
    intro h
    exact pow_ne_zero 2 hx.1 (ha.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,hn,hs,hsq,-⟩ := ReciprocalSums.Diophantine.Parity.signed_rep ha0
  have hnq : (n:ℚ)≠0 := by exact_mod_cast hn
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hat : a=t^2*(n:ℚ) := (div_eq_iff hnq).mp ht
  have ht0 : t≠0 := by intro he;rw [he,zero_pow (by decide),zero_mul] at hat;exact ha0 hat
  have htA : ι ℚ t≠0 := (map_ne_zero_iff _ (ι ℚ).injective).mpr ht0
  let y : AA := x/(ι ℚ t)
  have hy : y^2=(n:AA) := by
    dsimp [y]
    rw [div_pow,←ha,hat,map_mul,map_pow,map_intCast]
    field_simp
  have hy0 : y≠0 := div_ne_zero hx.1 htA
  have hiy : IsIntegral ℤ y := IsIntegral.of_pow (by decide : 0<2)
    (hy.symm ▸ (n:ZI).property)
  let r : ZI := ⟨y,hiy⟩
  have hyact (σ : GI) : σ y=sgnB ℚ (q σ)*y := by
    dsimp [y]
    rw [map_div₀,hx.2 σ (Subgroup.mem_top _),AlgEquiv.commutes,mul_div_assoc]
  refine ⟨n,hn,hs,r,Subtype.ext hy,?_⟩
  intro σ
  constructor
  · intro h
    apply Subtype.ext
    change σ y=y
    rw [hyact]
    have hq0 : q σ=0 := h
    simp [sgnB,hq0]
  · intro h
    have he : σ y=y := congrArg (fun v : ZI ↦ (v:AA)) h
    change q σ=0
    apply sgnB_inj (k:=ℚ)
    apply mul_right_cancel₀ hy0
    rw [←hyact,he]
    simp [sgnB]

end G5.RootChar
