import ReciprocalSums.RayClassGroups.DigitUp

/-!
# A compatible cyclotomic lift of a tame rational character

Normalize at the prescribed inertia lift, which may be different
from the quadratic test used to characterize rational characters.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField ReciprocalSums.TameSymbols ReciprocalSums.Selmer Filter
open scoped Classical Pointwise Topology

variable {r n : ℕ} [hr : Fact r.Prime] {s : GI}

theorem calibrate (hr8 : r%8=1) (hdiv : 2^(n+1)∣r-1) (hn : 0<n)
    (Y : GI →* Digit n) (hc : Continuous Y) (hi : ∀ g∈Outside r, Y g=1)
    (hY : Y s=Multiplicative.ofAdd 1) :
    ∃ C : GI →* Digit (n+1), Continuous C ∧ (∀ i, Off (r:ZI) i → C i=1) ∧
      C s=Multiplicative.ofAdd 1 ∧ ∀ i, down n (C i)=Y i := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ) r
  obtain ⟨g,e,hg,he,hq⟩ := cyclic_log hr8
  obtain ⟨q,t,hq',hs,hf,ho⟩ := moving_inertia hr8 hζ he hq
  have hr2 : ¬r∣2 := by
    have := hr.out.one_lt
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) h
    omega
  have ht : TestAt (Outside r) t := by
    intro φ hφ hu hσ
    exact MonoidHom.ext (G5.RootChar.one_prime_test_trivial φ hφ hr.out hr2
      (fun p hp hpe σ h => hu σ ⟨p,hp,hpe,h⟩) q hq' t hs hf hσ)
  obtain ⟨b,hb⟩ := solve_odd ho (Y t)
  obtain ⟨C,hC,hI,_,hE⟩ := cyclo_match hζ hg he hdiv b
  have hd : Y/C=1 := by
    apply ht.digit_zero
    · exact hc.div' hC
    · intro x hx
      rw [MonoidHom.div_apply,hi x hx,hI x hx,div_one]
    rw [MonoidHom.div_apply,hE,hb,div_self']
  have heq (x : GI) : Y x=b^(e (hζ.autToPow ℚ x)) :=
    (DFunLike.congr_fun (div_eq_one.mp hd) x).trans (hE x)
  have hg' := (heq s).symm.trans hY
  have ho' := exponent_odd hn hg'
  obtain ⟨a,ha⟩ := solve_odd ho' (Multiplicative.ofAdd 1:Digit (n+1))
  have hinj : Function.Injective (fun u : Digit n => u^(e (hζ.autToPow ℚ s))) :=
    (Finite.injective_iff_surjective).mpr (solve_odd ho')
  have he' : down n a=b := hinj (by
    change (down n a)^(e (hζ.autToPow ℚ s))=_
    rw [←map_pow,ha,down_gen]
    exact hg'.symm)
  obtain ⟨D,hD,hI',hE'⟩ := cyclo_upper hζ hg he hdiv a
  refine ⟨D,hD,hI',(hE' _).trans ha,fun i => ?_⟩
  rw [hE',map_pow,he',heq]

end ReciprocalSums.RayClassGroups
