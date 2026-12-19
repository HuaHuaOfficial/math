import ReciprocalSums.GaloisActions.CrossGGood

/-! Only the difference is torsion; the point may have arbitrary order. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Geometry
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups WeierstrassCurve NumberField Ideal
open G5.CTSk (onPoints onPoints_some pointHom act_some)
open ReciprocalSums.EllipticCurves.Good (Sp Inertia)
open ReciprocalSums.EllipticCurves.Inert (subfield)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.DescentCohomology.Geometry (outside_prime directions)
open ReciprocalSums.ResidualRepresentations (outside divisors)
open scoped Classical Topology Pointwise

variable {p a r : ℕ} {m b : ℚ} {g : GI} {S : Finset ℕ}


private theorem ratio_specializes {k : Type} [Field k] [Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (h : ¬p∣m.den) :
    Sp ρ (ι ℚ m) (subfield k (muBar m p)) := by
  have hd : (m.den:k)≠0 := mt (CharP.cast_eq_zero_iff k p _).mp h
  refine ⟨(m.num:ZI),(m.den:ZI),by rw [map_natCast]; exact hd,?_,?_⟩
  · have he : ι ℚ m=(m.num:AA)/(m.den:AA) := by
      simpa only [map_div₀,map_intCast,map_natCast] using (congrArg (ι ℚ) m.num_div_den).symm
    rw [map_intCast,map_natCast,he]
    exact (mul_div_cancel₀ _ (by exact_mod_cast m.den_ne_zero : (m.den:AA)≠0)).symm
  rw [map_intCast,map_natCast,muBar,map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ hd]


private theorem diff_at {k : Type} [Field k] [h : Fact p.Prime] [CharP k p]
    {ρ : ZI →+* k} (ha : m≠0) (hb : b≠0) (hab : m≠b)
    (ho : ¬p∣Series.cover m b)
    (hi : Inertia ρ g) (P : Geom m b) (hP : (2:ℕ)^a • (G5.CTSk.act (Triad.stable m b) g P-P)=0) :
    G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P-P=0 := by
  have ht := (Series.away (p:=p) ha hb hab ho).1
  simp only [Series.cover,h.out.dvd_mul,not_or] at ho
  obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩ := ho
  have hx := ratio_specializes (m:=m) (p:=p) ρ h₁
  have hy := ratio_specializes (m:=b) (p:=p) ρ h₂
  have he := good_fiber k ht
  have hu := emb_zero ha
  have hv := emb_zero hb
  have hw := (ι ℚ).injective.ne hab
  have hd := delta_ne hu hv hw
  obtain ⟨f,hf⟩ := specialization (ℓ:=p) hx hy hd he (halve hu hv hw)
  apply (exact_two hx hy hd he hf).inj_tors a
  · exact hP
  rw [map_sub,inertia_eq hf hi,sub_self]

theorem difference_at_odd (s : RadicalFrame m b) [Fact p.Prime]
    (_hp : ¬p∣2) (ho : ¬p∣bad m b) (hg : AtInertia p g)
    (P : Geom m b) (hP : (2:ℕ)^a • (G5.CTSk.act (Triad.stable m b) g P-P)=0) : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P-P=0 := by
  obtain ⟨Q,hQ,hc,hg⟩ := hg
  let L := FractionRing (ZI ⧸ Q)
  let : CharP L p := IsFractionRing.charP (ZI ⧸ Q) p
  let ρ := (algebraMap (ZI ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have hi : Inertia ρ g := fun x => congrArg (algebraMap (ZI ⧸ Q) L) (hg x)
  have ha := (s.pos.trans s.lt).ne'
  have hb := s.pos.ne'
  have hab := s.lt.ne'
  have hs := Series.supports ha hb hab
  have h₂ : p≠2 := by
    intro he
    apply ho
    rw [he]
    exact hs.1
  obtain ⟨r,hr,hr'⟩ := Series.clean_scale ha hb hab h₂ (mt (hs.2 p h₂).mp ho)
  obtain ⟨f,hf,hact⟩ := rational_scale (α:=m) (β:=b) hr
  apply hf
  rw [map_sub,hact,map_zero]
  have h₀ : r^2≠0 := pow_ne_zero 2 hr
  have hdiff : r^2*m≠r^2*b := fun he => hab (mul_left_cancel₀ h₀ he)
  exact diff_at (p:=p) (a:=a) (mul_ne_zero h₀ ha) (mul_ne_zero h₀ hb)
    hdiff hr' hi (f P) (by
      have h₀ := congrArg f hP
      rw [map_nsmul,map_sub,hact,map_zero] at h₀
      exact h₀)

variable {K:IntermediateField ℚ AA} {ρ:Γ K→*K.fixingSubgroup} {σ:Γ K} {U:Finset ℕ}

theorem off_difference (s:RadicalFrame m b) (hU:divisors (bad m b) ⊆ U)
    (ht:σ∈outside ρ r U) (P:Geom m b)
    (hP:(2:ℕ)^a • (G5.CTSk.act (Triad.stable m b) (ρ σ).val P-P)=0) :
    G5.CTSk.act (Triad.stable m b) (ρ σ).val P-P=0 := by
  rcases outside_prime ht with h|⟨p,hp,h₂,hpS,hpI⟩
  · rw [h]
    exact sub_eq_zero.mpr (Artin.act_one P)
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ bad m b := by
    intro h
    exact hpS (hU (Finset.mem_erase.mpr ⟨fun e => h₂ (dvd_of_eq e),
      Nat.mem_primeFactors.mpr ⟨hp,h,bad_ne s⟩⟩))
  exact difference_at_odd s h₂ hb hpI P hP


end ReciprocalSums.CrossPrime.Triad.Geometry
end
