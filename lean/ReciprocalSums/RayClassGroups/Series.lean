import ReciprocalSums.RayClassGroups.Anti
import ReciprocalSums.TameSymbols.Power
import ReciprocalSums.TameSymbols.Compare

/-!
# The actual tame action up to the precision of the cyclic quotient
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open PowerSeries Filter
open scoped Classical Pointwise Topology
variable {K : Type} [Field K] {n j : ℕ} {ξ : Γ K →* Digit n}

def series (ξ : Γ K →* Digit n) (x : Γ K) : PS :=
  twist (ξ x).toAdd.val

theorem series_one {x : Γ K} (hx : ξ x=1) : series ξ x=1 := by
  rw [series,hx]
  change twist ((0:ZMod (2^n)).val)=1
  rw [ZMod.val_zero,twist,pow_zero]

theorem action_to (hc : Continuous ξ) (hj : j<2^n) : ActTo j (series ξ) := by
  refine ⟨fun _ => twist_zero _,?_⟩
  intro i hi
  constructor
  · intro σ
    have h : ∀ᶠ τ in 𝓝 σ, ξ τ=ξ σ := hc.continuousAt.eventually
      ((isOpen_discrete ({ξ σ}:Set (Digit n))).eventually_mem (Set.mem_singleton _))
    filter_upwards [h] with τ ht
    rw [series,series,ht]
  intro σ τ
  rw [series,series,series,←twist_add]
  let a := (ξ (σ*τ)).toAdd.val
  let b := (ξ σ).toAdd.val+(ξ τ).toAdd.val
  have he : a ≡ b [MOD 2^n] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    unfold a b
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,map_mul]
    rfl
  exact (twist_low (hi.trans_lt hj) a).trans ((congrArg (fun k => coeff i (twist k))
    (show a%(2^n)=b%(2^n) from he)).trans (twist_low (hi.trans_lt hj) b).symm)

theorem linear_digit (hn : 0<n) (x : Γ K) :
    digit 1 (series ξ) x=ZMod.castHom (dvd_pow_self (2:ℕ) hn.ne') (ZMod 2) (ξ x).toAdd := by
  rw [digit,series,twist_one]
  let f := ZMod.castHom (dvd_pow_self (2:ℕ) hn.ne') (ZMod 2)
  exact (map_natCast f (ξ x).toAdd.val).symm.trans (congrArg f (ZMod.natCast_zmod_val _))

theorem even_anti (hn : 0<n) {x y : Γ K} (he : ξ y=(ξ x)⁻¹) :
    digit 1 (series ξ) y=digit 1 (series ξ) x := by
  rw [linear_digit hn,linear_digit hn,he,show ((ξ x)⁻¹).toAdd= -(ξ x).toAdd from rfl,
    map_neg]
  exact (by decide : ∀ a : ZMod 2, -a=a) _

theorem nonzero_anti (hn : 0<n) (hs : Function.Surjective ξ) :
    ∃ x : Γ K, digit 1 (series ξ) x≠0 := by
  obtain ⟨x,hx⟩ := hs (Multiplicative.ofAdd 1)
  refine ⟨x,?_⟩
  rw [linear_digit hn,hx,show (Multiplicative.ofAdd (1:ZMod (2^n))).toAdd=1 from rfl,map_one]
  exact one_ne_zero

end ReciprocalSums.RayClassGroups
