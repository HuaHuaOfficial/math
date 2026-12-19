import ReciprocalSums.LocalFields.OneRealSign

/-! Surjectivity of the full cyclotomic character on the chosen
closure. Approximate at each level using the rational cyclotomic
polynomial, then use compactness of the absolute Galois group. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule
open scoped Classical Topology

theorem cyc_level (u : ℤ_[2]ˣ) (n : ℕ) :
    ∃ g : GI, digits n (cyc g).val=digits n u.val := by
  let k := (digits n u.val).val
  have hk : (k:ZMod (2^n))=digits n u.val := ZMod.natCast_zmod_val _
  have hc : k.Coprime (2^n) := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [hk];exact u.isUnit.map (digits n))
  have hn : 0<2^n := by positivity
  obtain ⟨v,hv⟩ := integral_unity hn
  have h := hv.map_of_injective (FaithfulSMul.algebraMap_injective ZI AA)
  obtain ⟨τ,hτ⟩ := IsConjRoot.exists_algEquiv (show IsConjRoot ℚ
      ((algebraMap ZI AA v)^k) (algebraMap ZI AA v) from
    (Polynomial.cyclotomic_eq_minpoly_rat (h.pow_of_coprime _ hc) hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat h hn))
  have he : τ • v=v^k := by
    apply RingOfIntegers.ext
    change τ (algebraMap ZI AA v)=algebraMap ZI AA (v^k)
    rw [map_pow,hτ]
  exact ⟨τ,(cyc_at_unity hv he).trans hk⟩

theorem cyc_surj : Function.Surjective cyc := by
  intro u
  let f : GI → ℤ_[2] := fun g => (cyc g).val
  have hc : Continuous f := Units.continuous_val.comp cyc_cont
  have h : u.val ∈ closure (Set.range f) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
    obtain ⟨g,hg⟩ := cyc_level u n
    refine ⟨f g,⟨g,rfl⟩,lt_of_le_of_lt ?_ hn⟩
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
    exact hg.symm
  rw [(isCompact_range hc).isClosed.closure_eq] at h
  obtain ⟨g,hg⟩ := h
  exact ⟨g,Units.ext hg⟩

end ReciprocalSums.OnePlace
