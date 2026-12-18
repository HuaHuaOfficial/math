import AstraOneLocal

/-! Divide continuous dyadic characters with even values by two
without changing the ramification or conjugation conditions. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

def Reversed {H : Subgroup GI} (φ : H →* Dyadic) : Prop :=
  Continuous φ ∧ (∀ x : H, x.val∈OddInertia H → φ x=1) ∧
    ∀ u ∉ H, ∀ x y : H, y.val=u*x.val*u⁻¹ → φ y=(φ x)⁻¹

variable {H : Subgroup GI} {φ ψ : H →* Dyadic}

def scale (a : ℤ_[2]) : Dyadic →* Dyadic where
  toFun b := Multiplicative.ofAdd (a*b.toAdd)
  map_one' := congrArg Multiplicative.ofAdd (mul_zero a)
  map_mul' b c := congrArg Multiplicative.ofAdd (mul_add a b.toAdd c.toAdd)

theorem scale_cont (a : ℤ_[2]) : Continuous (scale a) := by
  change Continuous (fun b : ℤ_[2] => a*b)
  exact continuous_const.mul continuous_id

theorem scale_injective {a : ℤ_[2]} (ha : a≠0) : Function.Injective (scale a) :=
  fun _ _ h => Multiplicative.toAdd.injective
    (mul_left_cancel₀ ha (congrArg Multiplicative.toAdd h))

theorem Reversed.scaled (h : Reversed φ) (a : ℤ_[2]) : Reversed ((scale a).comp φ) := by
  exact ⟨(scale_cont a).comp h.1,fun x hx => by rw [MonoidHom.comp_apply,h.2.1 x hx,map_one],
    fun u hu x y e => by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,h.2.2 u hu x y e,map_inv]⟩

theorem Reversed.quot (h : Reversed φ) (k : Reversed ψ) : Reversed (φ/ψ) := by
  refine ⟨h.1.div' k.1,fun x hx => ?_,fun u hu x y e => ?_⟩
  · rw [MonoidHom.div_apply,h.2.1 x hx,k.2.1 x hx,div_one]
  rw [MonoidHom.div_apply,MonoidHom.div_apply,h.2.2 u hu x y e,k.2.2 u hu x y e]
  simp [div_eq_mul_inv,mul_comm]

theorem Reversed.half (h : Reversed φ) (he : low.comp φ=1) :
    ∃ ψ : H →* Dyadic, Reversed ψ ∧ ∀ x, scale 2 (ψ x)=φ x := by
  have hv (x : H) : ∃ b : Dyadic, scale 2 b=φ x := by
    have hi : digits 1 (φ x).toAdd=0 :=
      congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,mem_span_singleton,pow_one] at hi
    obtain ⟨a,ha⟩ := hi
    exact ⟨Multiplicative.ofAdd a,Multiplicative.toAdd.injective (by
      change 2*a=(φ x).toAdd
      simpa using ha.symm)⟩
  choose f hf using hv
  have hinj := scale_injective (by norm_num : (2:ℤ_[2])≠0)
  let ψ : H →* Dyadic :=
    { toFun := f
      map_one' := hinj (by rw [hf,map_one,map_one])
      map_mul' := fun x y => hinj (by rw [hf,map_mul,map_mul,hf,hf]) }
  have hh : ∀ x, scale 2 (ψ x)=φ x := hf
  refine ⟨ψ,⟨?_,fun x hx => ?_,fun u hu x y e => ?_⟩,hh⟩
  · apply ((scale_cont 2).isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.mpr
    rw [show (scale 2) ∘ ψ = (φ : H → Dyadic) from funext hh]
    exact h.1
  · apply hinj
    rw [hh,h.2.1 x hx,map_one]
  apply hinj
  rw [hh,map_inv,hh,h.2.2 u hu x y e]

theorem Reversed.zero_of_halves (s : H)
    (ht : ∀ ψ : H →* Dyadic, Reversed ψ → ψ s=1 → low.comp ψ=1)
    (h : Reversed φ) (hs : φ s=1) : φ=1 := by
  have hd (n : ℕ) : ∀ ψ : H →* Dyadic, Reversed ψ → ψ s=1 →
      ∀ x, (2:ℤ_[2])^n ∣ (ψ x).toAdd := by
    induction n with
    | zero => intro ψ _ _ x;rw [pow_zero];exact one_dvd _
    | succ n ih =>
      intro ψ hψ he x
      obtain ⟨η,hη,hf⟩ := hψ.half (ht ψ hψ he)
      have he' : η s=1 := scale_injective (by norm_num : (2:ℤ_[2])≠0)
        ((hf s).trans (he.trans (map_one _).symm))
      rw [pow_succ',←hf]
      exact mul_dvd_mul_left _ (ih η hη he' x)
  apply MonoidHom.ext
  intro x
  apply Multiplicative.toAdd.injective
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change digits n (φ x).toAdd=digits n 0
  rw [map_zero,←RingHom.mem_ker,PadicInt.ker_toZModPow,mem_span_singleton]
  simpa using hd n φ h hs x

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.Reversed.half
#print axioms G5.AstraOnePlace.Reversed.zero_of_halves

