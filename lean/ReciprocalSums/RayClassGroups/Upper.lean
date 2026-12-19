import ReciprocalSums.RayClassGroups.Anti

/-!
# Extending tame cyclotomic logarithms to the full two-part
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField ReciprocalSums.TameSymbols ReciprocalSums.Selmer Filter
open scoped Classical Pointwise Topology
variable {r n : ℕ} [hr : Fact r.Prime] {ζ : Ω ℚ} {g : (ZMod r)ˣ}
    {e : (ZMod r)ˣ → ℕ}

theorem off_cyclo (hζ : IsPrimitiveRoot ζ r) {τ : GI} (hτ : Off (r:ZI) τ) :
    hζ.autToPow ℚ τ=1 := by
  obtain ⟨Q,hQ,hc,he⟩ := hτ
  let k := FractionRing (ZI ⧸ Q)
  let f := algebraMap (ZI ⧸ Q) k
  let ρ := f.comp (Ideal.Quotient.mk Q)
  have hn : (r:k)≠0 := by
    rw [←map_natCast f,←map_natCast (Ideal.Quotient.mk Q)]
    exact mt (map_eq_zero_iff f (IsFractionRing.injective (ZI ⧸ Q) k)).mp
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hc)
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

theorem cyclo_upper (hζ : IsPrimitiveRoot ζ r) (hg : orderOf g=r-1)
    (he : ∀ u, g^(e u)=u) (hdiv : 2^n∣r-1) (b : Digit n) :
    ∃ C : GI →* Digit n, Continuous C ∧ (∀ i, Off (r:ZI) i → C i=1) ∧ ∀ i, C i=b^(e (hζ.autToPow ℚ i)) := by
  have hbn : b^(2^n:ℕ)=1 := by
    have h : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : b^Nat.card (Digit n)=1 := pow_card_eq_one'
    rwa [h] at hh
  have horder : IsOfFinOrder g := orderOf_pos_iff.mp
    (by rw [hg];exact Nat.sub_pos_of_lt hr.out.one_lt)
  have h₁ : b^(e 1)=1 := by
    obtain ⟨a,ha⟩ := dvd_trans (hg.symm ▸ hdiv : 2^n ∣ orderOf g)
      (orderOf_dvd_of_pow_eq_one (he 1))
    rw [ha,pow_mul,hbn,one_pow]
  let F := fun x : (ZMod r)ˣ => b^(e x)
  have hm (x y : (ZMod r)ˣ) : F (x*y)=F x*F y := by
    have h : e (x*y) ≡ e x+e y [MOD 2^n] :=
      (horder.pow_eq_pow_iff_modEq.mp (by rw [pow_add,he,he,he])).of_dvd (by
        rw [hg]
        exact hdiv)
    unfold F
    rw [←pow_add,pow_eq_pow_mod _ hbn,pow_eq_pow_mod (e x+e y) hbn]
    exact congrArg (fun m : ℕ => b^m) h
  let L : (ZMod r)ˣ →* Digit n := ⟨⟨F,h₁⟩,hm⟩
  let C := L.comp (hζ.autToPow ℚ)
  refine ⟨C,?_,?_,fun _ => rfl⟩
  · apply continuous_iff_continuousAt.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [cyclo_loc hζ i] with j hj
    exact congrArg L hj.symm
  intro i hi
  change L (hζ.autToPow ℚ i)=1
  rw [off_cyclo hζ hi,map_one]

end ReciprocalSums.RayClassGroups
