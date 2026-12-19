import ReciprocalSums.RayClassGroups.Restriction

/-!
# A full turn negates the new root

The sign in the single step drops out since the old degree is even.
The remaining sign is the true norm of a unit.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField
open scoped Classical Pointwise

theorem signed_turn {g : GI} {z u a : ZI} (ha : ∀ h : GI, h • a=a)
    (he : u*(g • z)=a*z) (j : ℕ) :
    (∏ i ∈ Finset.range j, g^i • u)*(g^j • z)=a^j*z := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh : (g^j • u)*(g^(j+1) • z)=a*(g^j • z) := by
      rw [pow_succ,mul_smul,←i_mul,he,i_mul,ha]
    rw [Finset.prod_range_succ,mul_assoc,hh,mul_left_comm,ih,pow_succ',mul_assoc]

theorem full_turn {g : GI} {z u : ZI} {m : ℕ} (hm : Even m)
    (he : u^2*(g • z^2)=z^2) (hn : (∏ i ∈ Finset.range m, g^i • u)= -1) :
    g^m • z= -z := by
  have h : (u*(g • z))^2=z^2 := by rw [mul_pow,←i_pow,he]
  obtain ⟨a,ha,hg,hp⟩ : ∃ a : ZI, (∀ h : GI, h • a=a) ∧ u*(g • z)=a*z ∧ a^m=1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact ⟨1,fun _ => smul_one _,by rwa [one_mul],one_pow _⟩
    exact ⟨-1,fun _ => by rw [smul_neg,smul_one],by rwa [neg_one_mul],hm.neg_one_pow⟩
  have h' := signed_turn ha hg m
  rw [hn,hp,one_mul,neg_one_mul] at h'
  simpa only [neg_neg] using congrArg Neg.neg h'

variable {K L : IntermediateField ℚ AA} [NumberField K] [NumberField L]
    [Algebra K L] [IsScalarTower K L AA] [IsGalois K L] [FiniteDimensional K L]
    {s : K.fixingSubgroup}

omit [NumberField L] [FiniteDimensional K L] in
theorem finite_res_integer (s : K.fixingSubgroup) (x : 𝓞 L) :
    algebraMap (𝓞 L) ZI (aut (finite_res L s) x)=s.val • algebraMap (𝓞 L) ZI x := by
  apply RingOfIntegers.ext
  change algebraMap L AA (algebraMap (𝓞 L) L (aut _ x))=s.val _
  rw [aut,algebraMap_galRestrict_apply]
  exact finite_res_apply s _

theorem norm_turn {u : (𝓞 L)ˣ}
    (hg : ∀ x : Gal(L/K), x∈Subgroup.zpowers (finite_res L s))
    (hu : Algebra.norm K (algebraMap (𝓞 L) L u.val)= -1) :
    (∏ i ∈ Finset.range (Module.finrank K L), s.val^i • algebraMap (𝓞 L) ZI u.val)= -1 := by
  let e := algebraMap (𝓞 L) ZI
  let f := algebraMap (𝓞 L) L
  have hh : (∏ i ∈ Finset.range (Module.finrank K L), aut ((finite_res L s)^i) u.val)= -1 := by
    apply RingOfIntegers.coe_injective
    rw [map_neg,map_one,map_prod]
    simp only [aut,algebraMap_galRestrict_apply]
    rw [prod_range hg (fun τ => τ (f u.val)),←Algebra.norm_eq_prod_automorphisms,hu,
      map_neg,map_one]
  have hi (i : ℕ) :
      e (aut ((finite_res L s)^i) u.val)=s.val^i • e u.val := by
    rw [←map_pow]
    exact finite_res_integer (s^i) u.val
  simpa only [map_prod,hi,map_neg,map_one] using congrArg e hh

end ReciprocalSums.RayClassGroups
