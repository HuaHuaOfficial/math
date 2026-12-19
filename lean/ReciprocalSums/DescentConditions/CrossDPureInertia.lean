import ReciprocalSums.DescentConditions.CrossDPureFit

/-! Inertia preserves all dyadic levels of the split cubic on a
smooth integral fibre. No global rank or radical hypotheses occur. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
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

private theorem pure_rat_away {k : Type} [Field k] [Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (h : ¬p∣m.den) :
    Sp ρ (ι ℚ m) (subfield k (muBar m p)) := by
  have hd : (m.den:k)≠0 := mt (CharP.cast_eq_zero_iff k p _).mp h
  refine ⟨(m.num:ZI),(m.den:ZI),by rw [map_natCast]; exact hd,?_,?_⟩
  · have he : ι ℚ m=(m.num:AA)/(m.den:AA) := by
      simpa only [map_div₀,map_intCast,map_natCast] using (congrArg (ι ℚ) m.num_div_den).symm
    rw [map_intCast,map_natCast,he]
    exact (mul_div_cancel₀ _ (by exact_mod_cast m.den_ne_zero : (m.den:AA)≠0)).symm
  rw [map_intCast,map_natCast,muBar,map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ hd]

private theorem pure_killed_difference {A:Type} [AddCommGroup A] (f:A→+A) {x:A} {n:ℕ}
    (h:n • x=0) : n • (f x-x)=0 := by
  rw [smul_sub,←map_nsmul,h,map_zero,sub_zero]

private theorem pure_exact_at {k : Type} [Field k] [h : Fact p.Prime] [CharP k p]
    {ρ : ZI →+* k} (ha : m≠0) (hb : b≠0) (hab : m≠b)
    (ho : ¬p∣Series.cover m b)
    (hi : Inertia ρ g) (P : Geom m b) (hP : (2:ℕ)^a • P=0) :
    G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P=P := by
  have ht := (Series.away (p:=p) ha hb hab ho).1
  simp only [Series.cover,h.out.dvd_mul,not_or] at ho
  obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩ := ho
  have hx := pure_rat_away (m:=m) (p:=p) ρ h₁
  have hy := pure_rat_away (m:=b) (p:=p) ρ h₂
  have he := good_fiber k ht
  have hu := emb_zero ha
  have hv := emb_zero hb
  have hw := (ι ℚ).injective.ne hab
  have hd := delta_ne hu hv hw
  obtain ⟨f,hf⟩ := specialization (ℓ:=p) hx hy hd he (halve hu hv hw)
  apply sub_eq_zero.mp
  apply (exact_two hx hy hd he hf).inj_tors a
  · change (2:ℕ)^a • (G5.CTSk.actHom (ReciprocalSums.CrossPrime.Triad.stable m b) g P-P)=0
    exact pure_killed_difference (G5.CTSk.actHom (ReciprocalSums.CrossPrime.Triad.stable m b) g) hP
  rw [map_sub,inertia_eq hf hi,sub_self]


theorem pure_on_cover [Fact p.Prime]
    (ha : m≠0) (hb : b≠0) (hab : m≠b)
    (ho : ¬p∣Series.cover m b) (hg : AtInertia p g)
    (P : Geom m b) (hP : (2:ℕ)^a • P=0) : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P=P := by
  obtain ⟨Q,hQ,hc,hg⟩ := hg
  let L := FractionRing (ZI ⧸ Q)
  let : CharP L p := IsFractionRing.charP (ZI ⧸ Q) p
  let ρ := (algebraMap (ZI ⧸ Q) L).comp (Ideal.Quotient.mk Q)
  have hi : Inertia ρ g := fun x => congrArg (algebraMap (ZI ⧸ Q) L) (hg x)
  exact pure_exact_at (p:=p) ha hb hab ho hi P hP

theorem pure_local [Fact p.Prime]
    (ha : m≠0) (hb : b≠0) (hab : m≠b)
    (ho : ¬p∣Series.cover m b) (c:GI) (t:Γ ℚ_[p])
    (ht:AtInertia p (ReciprocalSums.DescentCohomology.Tame.atVertex p c t))
    (P : Geom (m:ℚ_[p]) (b:ℚ_[p])) (hP : (2:ℕ)^a • P=0) :
    G5.CTSk.act (Triad.stable (m:ℚ_[p]) (b:ℚ_[p])) t P=P := by
  obtain ⟨X,hX,h⟩:=FixedOdd.lift_label ha hb hab c p a P hP
  have hv:=congrArg (Bank.put m b p c) (pure_on_cover ha hb hab ho ht X hX)
  rw [Bank.put_act,h] at hv
  exact hv

end ReciprocalSums.CrossPrime.Triad.Geometry
end
