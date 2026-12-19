import ReciprocalSums.RayClassGroups.Bound

/-!
# Open normal periods of truncated twisted cochains

The coefficient function need not be a group homomorphism. Its left
periods nevertheless form a normal subgroup because of the cocycle law.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter ReciprocalSums.Selmer ReciprocalSums.TameSymbols PowerSeries
open scoped Classical Topology

variable {K : Type} [Field K] {P c : Γ K → PS} {n j : ℕ}
    {ξ : Γ K →* Digit n} {x : Γ K}

def periods (j : ℕ) (c : Γ K → PS) : Subgroup (Γ K) where
  carrier := {g | ∀ τ, ∀ i ≤ j, coeff i (c (g*τ))=coeff i (c τ)}
  one_mem' := by intro τ i hi;rw [one_mul]
  mul_mem' := by
    intro x y hx hy τ i hi
    rw [mul_assoc,hx _ _ hi,hy _ _ hi]
  inv_mem' := by
    intro x hx τ i hi
    have he := hx (x⁻¹*τ) i hi
    rwa [mul_inv_cancel_left,eq_comm] at he

theorem periods_normal (hc : CocTo j P c) : (periods j c).Normal := by
  constructor
  intro g hg u τ i hi
  have ha : X^(j+1) ∣ c (g*(u⁻¹*τ))-c (u⁻¹*τ) := by
    apply X_pow_dvd_iff.mpr
    intro l hl
    rw [map_sub,sub_eq_zero]
    exact hg _ l (by omega)
  have hb := dvd_mul_of_dvd_right ha (P u)
  have hh := X_pow_dvd_iff.mp hb i (by omega)
  rw [mul_sub,map_sub,sub_eq_zero] at hh
  rw [mul_assoc,mul_assoc,(hc _ hi).2,map_add,hh,←map_add,←(hc _ hi).2,mul_inv_cancel_left]

theorem period_of_zero (hc : CocTo j (series ξ) c) (hx : ξ x=1)
    (hz : ∀ i ≤ j, coeff i (c x)=0) : x∈periods j c := by
  intro τ i hi
  rw [(hc _ hi).2,series_one hx,one_mul,map_add,hz _ hi,zero_add]

theorem periods_open (hξ : Continuous ξ) (hc : CocTo j (series ξ) c) :
    IsOpen (periods j c : Set (Γ K)) := by
  have hx : ∀ᶠ g in 𝓝 1, ξ g=1 :=
    hξ.continuousAt.eventually ((isOpen_discrete ({1}:Set (Digit n))).eventually_mem
      (show ξ 1∈({1}:Set (Digit n)) from map_one _))
  have hz (i : ℕ) (hi : i ≤ j) : ∀ᶠ g in 𝓝 1, coeff i (c g)=0 := by
    filter_upwards [(hc i hi).1 1] with g hg
    exact hg.trans (coc_one (P:=series ξ) (fun _ => twist_zero _) hc i hi)
  have ha (l : ℕ) (hl : l ≤ j) : ∀ᶠ g in 𝓝 1, ∀ i ≤ l, coeff i (c g)=0 := by
    induction l with
    | zero =>
      filter_upwards [hz 0 hl] with g hg
      intro i hi
      rwa [show i=0 by omega]
    | succ l ih =>
      filter_upwards [ih (by omega),hz (l+1) hl] with g hg hg'
      intro i hi
      rcases hi.eq_or_lt with h|h
      · rwa [h]
      exact hg i (by omega)
  apply (periods j c).isOpen_of_mem_nhds (g:=1)
  filter_upwards [hx,ha j le_rfl] with g hg hg'
  exact period_of_zero hc hg hg'

end ReciprocalSums.RayClassGroups
