import ReciprocalSums.TameSymbols.Generator
import ReciprocalSums.TameSymbols.Series
import ReciprocalSums.TameSymbols.Gauss

/-!
# The actual scalar action induced by the mod-r cyclotomic character
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower PowerSeries Filter InfiniteGalois
open scoped Classical Topology
variable {K : Type} [Field K] [CharZero K] {r : ℕ} [hr : Fact r.Prime]
    {ζ : Ω K} {g : (ZMod r)ˣ} {e : (ZMod r)ˣ → ℕ}

def tameAction (hζ : IsPrimitiveRoot ζ r) (e : (ZMod r)ˣ → ℕ) (σ : Γ K) : PS :=
  twist (e (hζ.autToPow K σ))

omit [CharZero K] in
theorem cyclo_loc (hζ : IsPrimitiveRoot ζ r) : Loc (hζ.autToPow K) := by
  intro σ
  have hs : ∀ᶠ τ in 𝓝 σ, (σ⁻¹*τ) ∈ MulAction.stabilizer (Γ K) ζ := by
    have h := (stabilizer_isOpen_of_isIntegral (K:=K) ζ).mem_nhds
      (show σ⁻¹*σ ∈ MulAction.stabilizer (Γ K) ζ by rw [inv_mul_cancel];exact Subgroup.one_mem _)
    exact (continuous_const.mul continuous_id).continuousAt (x:=σ) h
  filter_upwards [hs] with τ hτ
  have he : τ ζ=σ ζ := by
    have hh : (σ⁻¹*τ) ζ=ζ := hτ
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg σ hh
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hζ.autToPow_spec K τ,hζ.autToPow_spec K σ,he]

omit [CharZero K] in
theorem act_seven (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r)
    (hg : orderOf g=r-1) (he : ∀ u, g^(e u)=u) :
    ActTo 7 (tameAction hζ e) := by
  refine ⟨fun _ => twist_zero _,?_⟩
  intro i hi
  constructor
  · intro σ
    filter_upwards [cyclo_loc hζ σ] with τ hτ
    rw [tameAction,tameAction,hτ]
  intro σ τ
  rw [tameAction,tameAction,tameAction,←twist_add]
  apply twist_congr (by omega)
  exact log_eight hr8 hg he (by rw [pow_add,he,he,map_mul])

theorem act_linear (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r)
    (he : ∀ u, g^(e u)=u) (hq : quadraticChar (ZMod r) g= -1)
    {χ : Quad K} (hχ : Cuts (r:K) χ) (σ : Γ K) :
    coeff 1 (tameAction hζ e σ)=bits χ σ := by
  let a := hζ.autToPow K σ
  have h : qchar K r a=(-1:Ω K)^(e a) := by
    have hh : quadraticChar (ZMod r) (a:ZMod r)=(-1:ℤ)^(e a) :=
      calc
        _ = quadraticChar (ZMod r) ((g^(e a):(ZMod r)ˣ):ZMod r) := by rw [he]
        _ = _ := by rw [Units.val_pow_eq_pow_val,map_pow,hq]
    rw [qchar,MulChar.ringHomComp_apply,hh,map_pow,map_neg,map_one]
  have hn : resolvent hζ≠0 := by
    intro hz
    exact (map_ne_zero_iff _ (ι K).injective).mpr hχ.ne
      ((resolvent_sq hr8 hζ).symm.trans (by rw [hz,zero_pow (by decide : 2≠0)]))
  apply sgnB_inj (k:=K)
  apply mul_right_cancel₀ hn
  rw [bits_sign,←hχ.action (resolvent_sq hr8 hζ),resolvent_action,tameAction,twist_one]
  change sgnB K (e a:ZMod 2)*_=qchar K r a*_
  rw [h]
  suffices ∀ m : ℕ, sgnB K (m:ZMod 2)=(-1)^m by rw [this]
  intro m
  induction m with
  | zero => simp [sgnB]
  | succ i ih => rw [Nat.cast_succ,sgnB_add,ih,pow_succ];simp [sgnB]

end ReciprocalSums.TameSymbols
