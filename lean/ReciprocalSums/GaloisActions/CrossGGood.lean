import ReciprocalSums.GaloisActions.CrossGRelative
import ReciprocalSums.LevelStructures.CrossKReduction
import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.PrimeSelection.CrossPScale
import ReciprocalSums.Cohomology.CrossMScale
import ReciprocalSums.DescentCohomology.CTGeneration
import ReciprocalSums.DescentCohomology.CTGood

/-!
The marked two-torsion survives at every odd prime of good reduction.
A rational rescaling is used at that prime only. The set of excluded
odd primes is precisely the one cut out by the true Euler factors.
-/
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

def bad (m b : ℚ) : ℕ := Series.level m b

theorem bad_ne (_s : RadicalFrame m b) : bad m b ≠ 0 :=
  (zero_lt_one.trans (Series.level_gt m b)).ne'

private theorem rat_away {k : Type} [Field k] [Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (h : ¬p∣m.den) :
    Sp ρ (ι ℚ m) (subfield k (muBar m p)) := by
  have hd : (m.den:k)≠0 := mt (CharP.cast_eq_zero_iff k p _).mp h
  refine ⟨(m.num:ZI),(m.den:ZI),by rw [map_natCast]; exact hd,?_,?_⟩
  · have he : ι ℚ m=(m.num:AA)/(m.den:AA) := by
      simpa only [map_div₀,map_intCast,map_natCast] using (congrArg (ι ℚ) m.num_div_den).symm
    rw [map_intCast,map_natCast,he]
    exact (mul_div_cancel₀ _ (by exact_mod_cast m.den_ne_zero : (m.den:AA)≠0)).symm
  rw [map_intCast,map_natCast,muBar,map_div₀,map_intCast,map_natCast,mul_div_cancel₀ _ hd]

private theorem killed_difference {A:Type} [AddCommGroup A] (f:A→+A) {x:A} {n:ℕ}
    (h:n • x=0) : n • (f x-x)=0 := by
  rw [smul_sub,←map_nsmul,h,map_zero,sub_zero]

private theorem exact_at {k : Type} [Field k] [h : Fact p.Prime] [CharP k p]
    {ρ : ZI →+* k} (ha : m≠0) (hb : b≠0) (hab : m≠b)
    (ho : ¬p∣Series.cover m b)
    (hi : Inertia ρ g) (P : Geom m b) (hP : (2:ℕ)^a • P=0) :
    G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P=P := by
  have ht := (Series.away (p:=p) ha hb hab ho).1
  simp only [Series.cover,h.out.dvd_mul,not_or] at ho
  obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,_⟩,_⟩ := ho
  have hx := rat_away (m:=m) (p:=p) ρ h₁
  have hy := rat_away (m:=b) (p:=p) ρ h₂
  have he := good_fiber k ht
  have hu := emb_zero ha
  have hv := emb_zero hb
  have hw := (ι ℚ).injective.ne hab
  have hd := delta_ne hu hv hw
  obtain ⟨f,hf⟩ := specialization (ℓ:=p) hx hy hd he (halve hu hv hw)
  apply sub_eq_zero.mp
  apply (exact_two hx hy hd he hf).inj_tors a
  · change (2:ℕ)^a • (G5.CTSk.actHom (ReciprocalSums.CrossPrime.Triad.stable m b) g P-P)=0
    exact killed_difference (G5.CTSk.actHom (ReciprocalSums.CrossPrime.Triad.stable m b) g) hP
  rw [map_sub,inertia_eq hf hi,sub_self]

theorem at_odd (s : RadicalFrame m b) [Fact p.Prime]
    (ho : ¬p∣bad m b) (hg : AtInertia p g)
    (P : Geom m b) (hP : (2:ℕ)^a • P=0) : G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) g P=P := by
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
  rw [hact]
  have h₀ : r^2≠0 := pow_ne_zero 2 hr
  have hdiff : r^2*m≠r^2*b := fun he => hab (mul_left_cancel₀ h₀ he)
  exact exact_at (p:=p) (a:=a) (mul_ne_zero h₀ ha) (mul_ne_zero h₀ hb)
    hdiff hr' hi (f P) (by rw [←map_nsmul,hP,map_zero])

private theorem on_inj {k L : Type} [Field k] [Field L] {A : Affine k} {B : Affine L}
    (f : k →+* L) (h : A.map f=B) : Function.Injective (onPoints f h) := by
  rintro (_ | ⟨x,y,hx⟩) (_ | ⟨u,v,hu⟩) he
  · rfl
  · cases he
  · cases he
  simp only [onPoints_some,Affine.Point.some.injEq] at he ⊢
  exact ⟨f.injective he.1,f.injective he.2⟩

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {σ : Γ K}

theorem change_base (he : Intertwines i ρ)
    (h : ∀ Q : Geom m b, (2:ℕ)^a • Q=0 →
      G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) (ρ σ).val Q=Q)
    (P : Geom (m:K) (b:K)) (hP : (2:ℕ)^a • P=0) :
    G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable (m:K) (b:K)) σ P=P := by
  have hm : i.symm.toRingHom (ι K (m:K))=ι ℚ m := by simp
  have hd : i.symm.toRingHom (ι K (b:K))=ι ℚ b := by simp
  have heq := model_map i.symm.toRingHom hm hd
  let f : Geom (m:K) (b:K) →+ Geom m b := pointHom i.symm.toRingHom heq
  have ho (x : Ω K) : i.symm (σ x)=(ρ σ).val (i.symm x) := by
    apply i.injective
    rw [he,i.apply_symm_apply,i.apply_symm_apply]
  have hc : f (G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable (m:K) (b:K)) σ P)=G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) (ρ σ).val (f P) := by
    change onPoints i.symm.toRingHom heq (G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable (m:K) (b:K)) σ P) =
      G5.CTSk.act (ReciprocalSums.CrossPrime.Triad.stable m b) (ρ σ).val (onPoints i.symm.toRingHom heq P)
    cases P with
    | zero => rfl
    | some x y h =>
      erw [act_some,onPoints_some,onPoints_some,act_some,Affine.Point.some.injEq]
      exact ⟨ho x,ho y⟩
  apply on_inj i.symm.toRingHom heq
  exact hc.trans (h _ (by rw [←map_nsmul,hP,map_zero]))

theorem fixed (s : RadicalFrame m b) (he : Intertwines i ρ)
    (hS : divisors (bad m b) ⊆ S) (ht : σ∈outside ρ r S)
    (P : Geom (m:K) (b:K)) (hP : (2:ℕ)^a • P=0) :
    Artin.act (m:K) (b:K) σ P=P := by
  refine change_base he ?_ P hP
  intro Q hQ
  rcases outside_prime ht with h|⟨p,hp,h₂,hpS,hpI⟩
  · rw [h]
    exact Artin.act_one Q
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ bad m b := by
    intro h
    exact hpS (hS (Finset.mem_erase.mpr ⟨fun e => h₂ (dvd_of_eq e),
      Nat.mem_primeFactors.mpr ⟨hp,h,bad_ne s⟩⟩))
  exact at_odd s hb hpI Q hQ

end ReciprocalSums.CrossPrime.Triad.Geometry
