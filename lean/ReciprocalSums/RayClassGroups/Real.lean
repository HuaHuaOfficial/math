import ReciprocalSums.RayClassGroups.Cyclo
import ReciprocalSums.LocalFields.OneCoherent
import ReciprocalSums.Sieve.RootCharClassify

/-!
# Realness of tame rational two-power characters below full precision

Only the quadratic-character test at r is needed. We match a character
at that test by a power of the ordinary mod-r cyclotomic logarithm.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField ReciprocalSums.TameSymbols ReciprocalSums.Selmer Filter
open scoped Classical Pointwise Topology

def Outside (r : ℕ) : Set GI := {g | ∃ p : ℕ, p.Prime ∧ p≠r ∧ AtInertia p g}

variable {r n : ℕ} [hr : Fact r.Prime] {ζ : Ω ℚ} {g : (ZMod r)ˣ}
    {e : (ZMod r)ˣ → ℕ}

theorem cyclo_match (hζ : IsPrimitiveRoot ζ r) (hg : orderOf g=r-1)
    (he : ∀ u, g^(e u)=u) (hdiv : 2^(n+1)∣r-1) (b : Digit n) :
    ∃ C : GI →* Digit n, Continuous C ∧ (∀ i∈Outside r, C i=1) ∧
      (∀ c : GI, c^2=1 → C c=1) ∧ ∀ i, C i=b^(e (hζ.autToPow ℚ i)) := by
  have hbn : b^(2^n:ℕ)=1 := by
    have h : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : b^Nat.card (Digit n)=1 := pow_card_eq_one'
    rwa [h] at hh
  have horder : IsOfFinOrder g := orderOf_pos_iff.mp
    (by rw [hg];exact Nat.sub_pos_of_lt hr.out.one_lt)
  have h₁ {x : (ZMod r)ˣ} (hx : x^2=1) : b^(e x)=1 := by
    have h : 2^(n+1)∣e x*2 := dvd_trans (hg.symm ▸ hdiv)
      (orderOf_dvd_of_pow_eq_one (by rw [pow_mul,he,hx]))
    rw [pow_succ] at h
    obtain ⟨a,ha⟩ := (mul_dvd_mul_iff_right (by decide : (2:ℕ)≠0)).mp h
    rw [ha,pow_mul,hbn,one_pow]
  let F := fun x : (ZMod r)ˣ => b^(e x)
  have hm (x y : (ZMod r)ˣ) : F (x*y)=F x*F y := by
    have h : e (x*y) ≡ e x+e y [MOD 2^n] :=
      (horder.pow_eq_pow_iff_modEq.mp (by rw [pow_add,he,he,he])).of_dvd (by
        rw [hg]
        exact dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hdiv)
    unfold F
    rw [←pow_add,pow_eq_pow_mod _ hbn,pow_eq_pow_mod (e x+e y) hbn]
    exact congrArg (fun m : ℕ => b^m) h
  let L : (ZMod r)ˣ →* Digit n := ⟨⟨F,h₁ (by rw [one_pow])⟩,hm⟩
  let C := L.comp (hζ.autToPow ℚ)
  refine ⟨C,?_,?_,?_,fun _ => rfl⟩
  · apply continuous_iff_continuousAt.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [cyclo_loc hζ i] with j hj
    exact congrArg L hj.symm
  · rintro i ⟨p,hp,hne,hi⟩
    change L (hζ.autToPow ℚ i)=1
    rw [inertia_cyclo hζ hp hne hi,map_one]
  intro c hc
  exact h₁ (x:=hζ.autToPow ℚ c) (by rw [←map_pow,hc,map_one])

theorem tame_real (hr8 : r%8=1) (hdiv : 2^(n+1)∣r-1)
    (Y : GI →* Digit n) (hc : Continuous Y) (hi : ∀ g∈Outside r, Y g=1)
    {c : GI} (hc₂ : c^2=1) : Y c=1 := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ) r
  obtain ⟨g,e,hg,he,hq⟩ := cyclic_log hr8
  obtain ⟨q,s,hq',hs,hf,ho⟩ := moving_inertia hr8 hζ he hq
  have hr2 : ¬r∣2 := by
    have := hr.out.one_lt
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have ht : TestAt (Outside r) s := by
    intro φ hφ hu hσ
    exact MonoidHom.ext (G5.RootChar.one_prime_test_trivial φ hφ hr.out hr2
      (fun p hp hpe σ h => hu σ ⟨p,hp,hpe,h⟩) q hq' s hs hf hσ)
  obtain ⟨b,hb⟩ := solve_odd ho (Y s)
  obtain ⟨C,hC,hI,hR,hE⟩ := cyclo_match hζ hg he hdiv b
  have hd : Y/C=1 := by
    apply ht.digit_zero
    · exact hc.div' hC
    · intro x hx
      rw [MonoidHom.div_apply,hi x hx,hI x hx,div_one]
    rw [MonoidHom.div_apply,hE,hb,div_self']
  exact (DFunLike.congr_fun (div_eq_one.mp hd) c).trans (hR c hc₂)

end ReciprocalSums.RayClassGroups
