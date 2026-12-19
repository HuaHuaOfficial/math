import ReciprocalSums.RayClassGroups.OddInertia
import ReciprocalSums.RayClassGroups.Joint

/-!
# First coefficient at old odd Frobenius elements

The rational radical r is detected at every split old prime p by the
same generator test p modulo r used in PrimeAt.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open ReciprocalSums.EllipticCurves.Tower Ideal PowerSeries
open scoped Classical Pointwise NumberTheorySymbols
variable {r p : ℕ} [hr : Fact r.Prime] [hp : Fact p.Prime]

theorem reciprocal_nonsquare (hr8 : r%8=1) (ho : ¬p∣2)
    (h : ¬IsSquare (p:ZMod r)) : ¬IsSquare (r:ZMod p) := by
  have hn : (p:ZMod r)≠0 := by intro hz;rw [hz] at h;exact h IsSquare.zero
  have he : p≠r := by intro hpr;subst p; exact hn (ZMod.natCast_self _)
  have hn' : (r:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff r p).mp
    (mt (Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp he)
  have hodd : Odd p := hp.out.odd_of_ne_two (fun hh => ho (by rw [hh]))
  intro hs
  have h₁ : J((r:ℤ) | p)=1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff' p hn').mpr hs
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by omega : r%4=1) hodd,
    ←jacobiSym.legendreSym.to_jacobiSym] at h₁
  exact h ((legendreSym.eq_one_iff' r hn).mp h₁)

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {κ : Quad K} {σ : Γ K}

theorem Intertwines.old_bit (he : Intertwines i ρ)
    (hr8 : r%8=1) (ho : ¬p∣2) (h : ¬IsSquare (p:ZMod r))
    (hκ : Cuts (r:K) κ) (hf : AbsoluteFrob p (ρ σ).val) : bits κ σ=1 := by
  unfold bits
  apply ite_eq_right
  intro hzero
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (r:ZI)
  have hz' : i (z:AA)^2=ι K (r:K) := by
    have hm := congrArg (algebraMap ZI AA) hz
    rw [map_pow,map_natCast] at hm
    rw [←map_pow,show (z:AA)^2=(r:AA) from hm,map_natCast,map_natCast]
  have hzfix : (ρ σ).val • z=z := by
    apply RingOfIntegers.ext
    change (ρ σ).val (z:AA)=(z:AA)
    apply i.injective
    rw [he,hκ.action hz',hzero,sign_one,one_mul]
  obtain ⟨k,hk,hcp,m,hm⟩ := hf.field
  have hzF : m z^p=m z := by rw [←hm,hzfix]
  obtain ⟨a,ha⟩ := fixed_of_frobenius hzF
  apply reciprocal_nonsquare hr8 ho h
  apply (isSquare_iff_exists_sq _).mpr
  let f := ZMod.castHom (dvd_refl p) k
  refine ⟨a,f.injective ?_⟩
  rw [map_pow,show f a=m z from ha,←map_pow,hz,map_natCast,map_natCast]

end ReciprocalSums.RayClassGroups
