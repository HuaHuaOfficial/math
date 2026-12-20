import ReciprocalSums.RayClassGroups.Digit
import ReciprocalSums.TameSymbols.Power
import ReciprocalSums.Arithmetic.CycloResidue

/-!
# A tame cyclotomic character interpolating an arbitrary inertia value
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField ReciprocalSums.TameSymbols ReciprocalSums.Selmer Filter
open scoped Classical Pointwise Topology
variable {r n : ℕ} [hr : Fact r.Prime] {ζ : Ω ℚ} {g : (ZMod r)ˣ}
    {e : (ZMod r)ˣ → ℕ}

theorem inertia_cyclo (hζ : IsPrimitiveRoot ζ r)
    {p : ℕ} (hp : p.Prime) (hne : p≠r) {τ : GI} (hτ : AtInertia p τ) :
    hζ.autToPow ℚ τ=1 := by
  obtain ⟨Q,hQ,hc,he⟩ := hτ
  let k := FractionRing (ZI ⧸ Q)
  let f := algebraMap (ZI ⧸ Q) k
  let ρ := f.comp (Ideal.Quotient.mk Q)
  let : CharP k p := IsFractionRing.charP (ZI ⧸ Q) p
  have hn : (r:k)≠0 := mt (CharP.cast_eq_zero_iff k p r).mp
    (mt (Nat.prime_dvd_prime_iff_eq hp hr.out).mp hne)
  let z : ZI := ⟨ζ,hζ.isIntegral hr.out.pos⟩
  have hz : IsPrimitiveRoot z r := IsPrimitiveRoot.of_map_of_injective
    (f:=algebraMap ZI AA) hζ RingOfIntegers.coe_injective
  have h : z^(hζ.autToPow ℚ τ).val.val=τ • z :=
    RingOfIntegers.ext (hζ.autToPow_spec ℚ τ)
  have ht : ρ (τ • z)=ρ z := congrArg f (he z)
  apply Units.ext
  apply ZMod.val_injective
  apply (reduce_primitive ρ hn hz).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [←map_pow,h,ht,Units.val_one,ZMod.val_one,pow_one]

theorem moving_inertia (hr8 : r%8=1) (hζ : IsPrimitiveRoot ζ r)
    (he : ∀ u, g^(e u)=u) (hq : quadraticChar (ZMod r) g= -1) :
    ∃ (q : ZI) (s : GI), q^2=(r:ZI) ∧ AtInertia r s ∧ s • q= -q ∧
      Odd (e (hζ.autToPow ℚ s)) := by
  have hh : resolvent hζ^2=(r:AA) := by
    rw [resolvent_sq hr8 hζ,map_natCast]
  let q : ZI := ⟨resolvent hζ,IsIntegral.of_pow (show 0<2 by decide)
    (hh.symm ▸ (r:ZI).property)⟩
  have hq' : q^2=(r:ZI) := RingOfIntegers.ext hh
  obtain ⟨s,hs,hf⟩ := inertia_flip hr.out hq'
  refine ⟨q,s,hq',hs,hf,log_odd he hq ?_⟩
  intro ha
  have ht := (quadraticChar_one_iff_isSquare (hζ.autToPow ℚ s).ne_zero).mpr ha
  have h : s • q=q := by
    apply RingOfIntegers.ext
    change s (resolvent hζ)=resolvent hζ
    rw [resolvent_action,qchar,MulChar.ringHomComp_apply,ht,map_one,one_mul]
  have hn : q≠0 := fun h0 => by
    rw [h0,zero_pow (by decide : 2≠0)] at hq'
    exact (Nat.cast_ne_zero.mpr hr.out.ne_zero) hq'.symm
  exact (mul_ne_zero (by norm_num : (2:ZI)≠0) hn) (by linear_combination hf-h)

theorem solve_odd {m : ℕ} (hm : Odd m) (x : Digit n) :
    ∃ b : Digit n, b^m=x := by
  let u := ZMod.unitOfCoprime m ((Nat.coprime_two_right.mpr hm).pow_right n)
  refine ⟨Multiplicative.ofAdd ((u⁻¹).val*x.toAdd),Multiplicative.toAdd.injective ?_⟩
  change m • ((u⁻¹: (ZMod (2^n))ˣ).val*x.toAdd)=x.toAdd
  rw [nsmul_eq_mul,show (m:ZMod (2^n))=u.val from rfl,←mul_assoc,Units.mul_inv,one_mul]

end ReciprocalSums.RayClassGroups
