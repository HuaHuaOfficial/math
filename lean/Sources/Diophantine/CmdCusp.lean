import DotsLoomFibre

/-! Depletion for a genuine (but not yet period-normalised) weight-two
primitive. The input needs the correct coefficients only off N.
No lattice condition, no old-prime coefficient and no equality at a
single exceptional sample is postulated. -/
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Loom
open UpperHalfPlane DotsMod.Projector ArithmeticFunction CM.QSeries
open scoped MatrixGroups Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {M N r : ℕ} {F : ℍ → ℂ} {m : ℚ}

/-- A rational translate preserves simultaneous boundedness at all cusps.
Factor its denominator by one prime and use the existing Hecke-branch
permutation. No identification of a period lattice is involved. -/
theorem translated (hf : F ∈ mild) (hr : 0 < r) (i : Fin r) :
    (fun z => F (shift i z)) ∈ mild := by
  induction r using Nat.strong_induction_on generalizing F with
  | ind r ih =>
    by_cases hr1 : r = 1
    · subst r
      have hz : shift i = id := by
        funext z
        apply UpperHalfPlane.ext
        change (z : ℂ) + (i.val : ℂ) / 1 = z
        simp
      simpa only [hz, id_eq] using hf
    obtain ⟨p,hp,d,he⟩ := Nat.exists_prime_and_dvd hr1
    subst r
    let : Fact p.Prime := ⟨hp⟩
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hr)
    have hdp : d < p*d := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hd
    let j : Fin d := ⟨i.val % d, Nat.mod_lt _ hd⟩
    let k : Fin p := ⟨i.val / d, (Nat.div_lt_iff_lt_mul hd).mpr i.isLt⟩
    have hq : ∀ z : ℍ, shift i z = node p (some k) (shift j (node p none z)) := by
      intro z
      apply UpperHalfPlane.ext
      change (z:ℂ)+(i.val:ℂ)/(↑(p*d:ℕ):ℂ) =
        (((p:ℂ)*z+(j.val:ℂ)/d)+k.val)/p
      have hx : (j.val:ℂ) + d*(k.val:ℂ) = i.val := by
        exact_mod_cast Nat.mod_add_div i.val d
      rw [Nat.cast_mul, ← hx]
      have hp0 : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp
      ring
    simp_rw [hq]
    exact mild_node (ih d hdp (mild_node hf (some k)) hd j) (p:=p) none

theorem mild_clean (hf : F ∈ mild) (N : ℕ) : clean N F ∈ mild := by
  have hpack (r : ℕ) (hr : r ∈ N.divisors) : packet r F ∈ mild := by
    have he : packet r F = ∑ i : Fin r, fun z => F (shift i z) := by
      funext z
      simp only [packet, Finset.sum_apply]
    rw [he]
    exact mild.sum_mem (fun i _ => translated hf (Nat.pos_of_mem_divisors hr) i)
  have he : clean N F =
      ∑ r ∈ N.divisors, (moebius r * ((N/r:ℕ):ℤ)) • packet r F := by
    funext z
    simp only [clean, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact mild.sum_mem (fun r hr => mild.zsmul_mem (hpack r hr) _)

theorem AdditiveLaw.packet_eq (h : AdditiveLaw M F) (hm : M∣N)
    (hr : r ∈ N.divisors) {γ : SL(2,ℤ)} (hg : ((N^2:ℕ):ℤ) ∣ γ 1 0) (z w : ℍ) :
    packet r F (γ • z) - packet r F z = packet r F (γ • w) - packet r F w := by
  have hd : (r:ℤ)^2 ∣ γ 1 0 := by
    apply dvd_trans _ hg
    exact_mod_cast pow_dvd_pow_of_dvd (Nat.dvd_of_mem_divisors hr) 2
  obtain ⟨π,hπ⟩ := conjugates (Nat.pos_of_mem_divisors hr) hd
  have ht : (M:ℤ) ∣ γ 1 0 := by
    apply dvd_trans _ hg
    have hel : M ∣ N^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hm _
    exact_mod_cast hel
  unfold packet
  rw [←Equiv.sum_comp π (fun i => F (shift i z)),
      ←Equiv.sum_comp π (fun i => F (shift i w)),
      ←Finset.sum_sub_distrib, ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨θ,hθ,he⟩ := hπ i
  obtain ⟨c,hc⟩ := h θ (by rwa [hθ])
  rw [←he,←he,hc,hc]
  abel

theorem AdditiveLaw.cleaned (h : AdditiveLaw M F) (hm : M∣N) :
    AdditiveLaw (N^2) (clean N F) := by
  intro γ hg
  let w : ℍ := Classical.arbitrary ℍ
  refine ⟨clean N F (γ • w) - clean N F w,fun z => ?_⟩
  rw [add_comm, ←sub_eq_iff_eq_add]
  unfold clean
  rw [←Finset.sum_sub_distrib, ←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun r hr => by
    rw [←smul_sub,←smul_sub,h.packet_eq hm hr hg z w])

theorem AdditiveLaw.scaled (h : AdditiveLaw M F) (c : ℂ) :
    AdditiveLaw M (fun z => c*F z) := by
  intro γ hg
  obtain ⟨u,hu⟩ := h γ hg
  exact ⟨c*u,fun z => by simp only [hu,mul_add]⟩

/-- The exact undeformed primitive needed for the integral inverse.
No change in q and no artificial choice of the coefficients at bad primes. -/
theorem primitive_at {b : ℕ → ℂ} (hN : 1 < N) (hm : M ∣ N)
    (hf : F ∈ mild) (had : AdditiveLaw M F) (hs : series b F)
    (ha : agrees m N 1 b) :
    let G := fun z : ℍ => eichler m N 0 z
    G ∈ mild ∧ AdditiveLaw (N^2) G := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (fun z : ℍ => (N:ℂ)⁻¹ * clean N F z) =
      fun z : ℍ => eichler m N 0 z := by
    funext z
    rw [clean_value hN hs ha z, mul_one, inv_mul_cancel_left₀ hn]
    exact congrFun (CM.AxisPair.disk_squared m N) _
  exact he ▸ (show (fun z => (N:ℂ)⁻¹ * clean N F z) ∈ mild ∧
      AdditiveLaw (N^2) (fun z => (N:ℂ)⁻¹ * clean N F z) from
    ⟨mild_scale (mild_clean hf N) _, (had.cleaned hm).scaled _⟩)

#print axioms translated
#print axioms mild_clean
#print axioms AdditiveLaw.packet_eq
#print axioms AdditiveLaw.cleaned
#print axioms primitive_at
end DotsCurve.Center.Receiver.Frey.Loom
end
