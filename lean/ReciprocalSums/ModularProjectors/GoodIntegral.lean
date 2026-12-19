import ReciprocalSums.ModularProjectors.GoodOrigin
import ReciprocalSums.ModularProjectors.GoodPlace

/-! Normalize the integral homogeneous representatives at
infinity by removing the exact common power. This is an identity in
convergent series on the whole unit disk, not a truncation argument. -/
set_option autoImplicit false
set_option maxHeartbeats 695000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
open ReciprocalSums.ModularForms.Projector UpperHalfPlane Filter PowerSeries analytic
open Center.Receiver.CM.QSeries
open scoped Classical Topology
local notation "ιℤ" => Int.castRingHom ℂ

def c (A : IntCoord) (n : ℕ) := ((PowerSeries.coeff n (formal ιℤ A) : ℤ) : ℂ)

lemma expansion (A : IntCoord) : series (c A) (val A) := by
  intro z
  simpa only [coeff_map,Function.Periodic.qParam,Complex.ofReal_one,div_one,
    qt,c,val,Int.coe_castRingHom] using series_at A z

theorem lead_exists (A : IntCoord) (h : ∀ᶠ z : ℍ in atImInfty, val A z≠0) :
    ∃ n : ℕ, ∃ a : ℂ, a≠0 ∧ Lead (val A) n a := by
  obtain ⟨z,hz⟩ := h.exists
  have he : ∃ j, c A j ≠0 := by
    by_contra! hh
    have r := (expansion A z).tsum_eq
    simp only [hh,zero_mul,tsum_zero] at r
    exact hz r.symm
  refine ⟨Nat.find he,c A (Nat.find he),Nat.find_spec he,
    lead_of_series (expansion A) ?_⟩
  intro i hi
  exact not_not.mp (Nat.find_min he hi)

theorem trim {A : IntCoord} {n : ℕ} {a : ℂ} (h : Lead (val A) n a) :
    ∃ B : IntCoord, ((constantCoeff (formal ιℤ B) : ℤ) : ℂ)=a ∧
      ∀ z : ℍ, val B z = val A z / (qt z)^n := by
  obtain ⟨he,hz⟩ := h.read (expansion A)
  let S := PowerSeries.mk (fun i : ℕ => coeff (i+n) (formal ιℤ A))
  have hS : Wheel.QAt (fun z => val A z/(qt z)^n) (PowerSeries.map ιℤ S) := by
    intro z
    have ht := (hasSum_nat_add_iff' n).mpr (expansion A z)
    have hs : ∑ i ∈ Finset.range n, c A i * qt z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i (Finset.mem_range.mp hi),zero_mul]
    rw [hs,sub_zero] at ht
    refine (ht.div_const (qt z ^ n)).congr_fun (fun i => ?_)
    simp only [S,coeff_map,coeff_mk,Int.coe_castRingHom,c,qt,Function.Periodic.qParam,
      Complex.ofReal_one,div_one,pow_add,←mul_assoc]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.exp_ne_zero _))).symm
  refine ⟨⟨(S,fun z => val A z/(qt z)^n),hS⟩,?_,fun _ => rfl⟩
  change ((constantCoeff S : ℤ):ℂ)=a
  simpa only [S,←coeff_zero_eq_constantCoeff_apply,coeff_mk,zero_add] using
    (show ((coeff n (formal ιℤ A) : ℤ):ℂ)=a from he)

lemma quot_zero {X Y : IntCoord} {n : ℕ} {a : ℂ} (h : Lead (val Y) n a)
    (hy : ∀ᶠ z : ℍ in atImInfty, val Y z≠0)
    (ht : Tendsto (fun z => val X z / val Y z) atImInfty (𝓝 0)) :
    Lead (val X) n 0 := by
  have hi := ht.mul h
  rw [zero_mul] at hi
  apply hi.congr'
  filter_upwards [hy] with z hz
  rw [←mul_div_assoc,div_mul_cancel₀ _ hz]

theorem primitive (B : Coord IntCoord)
    (hy : ∀ᶠ z : ℍ in atImInfty, val (B 1) z≠0)
    (hx : Tendsto (fun z => val (B 0) z / val (B 1) z) atImInfty (𝓝 0))
    (hz : Tendsto (fun z => val (B 2) z / val (B 1) z) atImInfty (𝓝 0)) :
    ∃ A : Coord IntCoord, ∃ n : ℕ,
      constantCoeff (formal ιℤ (A 0))=0 ∧
      constantCoeff (formal ιℤ (A 1))≠0 ∧
      constantCoeff (formal ιℤ (A 2))=0 ∧
      ∀ i : Fin 3, ∀ z : ℍ, val (A i) z=val (B i) z/(qt z)^n := by
  obtain ⟨n,a,ha,h⟩ := lead_exists _ hy
  obtain ⟨X,hX,hx'⟩ := trim (quot_zero h hy hx)
  obtain ⟨Y,hY,hy'⟩ := trim h
  obtain ⟨Z,hZ,hz'⟩ := trim (quot_zero h hy hz)
  refine ⟨![X,Y,Z],n,Int.cast_eq_zero.mp hX,?_,Int.cast_eq_zero.mp hZ,?_⟩
  · exact fun h₀ => ha (hY.symm.trans (Int.cast_eq_zero.mpr h₀))
  intro i
  fin_cases i
  · exact hx'
  · exact hy'
  · exact hz'

end ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
end

/-! Specialize the same mark, not the elliptic curve up to
quadratic twist. No auxiliary primality assumption on the conductor. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
open ReciprocalSums.ModularForms.Projector WeierstrassCurve ReciprocalSums.Selmer UpperHalfPlane Filter
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.QSeries
open Center.Receiver.CM.Return.Landing
open scoped Classical Topology

variable {N : ℕ} {L : PeriodPair} {a d : ℂ} {m : ℚ}
  (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d) (he : WP.lam L a d=(m:ℂ))
  {F : ℍ → ℂ} {b : ℕ → ℚ}

lemma true_read {p : Coord ℂ} {u : ℂ} (hu : u∉L.lattice)
    (hn : p 2≠0) (hX : p 0=p 2*WP.x L a d u) (hY : p 1=p 2*D.y u) :
    Shows p (periodMap D he u) := by
  have ho : (ReciprocalSums.EllipticCurves.E (m:ℂ)).Nonsingular (WP.x L a d u) (D.y u) := by
    rw [←he];exact D.regular hu
  have hx := (div_eq_iff hn).mpr (hX.trans (mul_comm ..))
  have hy := (div_eq_iff hn).mpr (hY.trans (mul_comm ..))
  have hr : (model (m:ℂ)).Nonsingular p := by
    apply (Projective.nonsingular_of_Z_ne_zero hn).mpr
    change (ReciprocalSums.EllipticCurves.E (m:ℂ)).Nonsingular (p 0 / p 2) (p 1 / p 2)
    rwa [hx,hy]
  have ht : periodMap D he u = .some _ _ ho :=
    congrArg (onPoints (RingHom.id ℂ) (m:=WP.lam L a d) (n:=(m:ℂ)) he) (D.off hu)
  refine ⟨hr,(Projective.Point.toAffine_of_Z_ne_zero hr hn).trans ?_⟩
  rw [ht]
  erw [Affine.Point.some.injEq]
  exact ⟨hx,hy⟩

theorem integral_chart (hN : 1<N) (hf : F∈lifted N L)
    (hs : series (fun n => (b n:ℂ)/D.r) F) (hz : b 0=0) (ho : b 1≠0) :
    ∃ A : Coord IntCoord, Triples.Chart A (fun z => periodMap D he (F z)) := by
  obtain ⟨M,hM⟩ := Core.marked_germ D he hN hf hs hz ho
  obtain ⟨B,V,hV⟩ := homogeneous hN M
  have heq : ∀ᶠ z : ℍ in atImInfty,
      val (B 2) z ≠ 0 ∧ val (B 0) z = val (B 2) z * WP.x L a d (F z) ∧
        val (B 1) z = val (B 2) z * D.y (F z) := by
    filter_upwards [hM] with z h
    obtain ⟨hn,hw⟩ := hV z
    rw [hw 0,hw 1,hw 2,h.2.1,h.2.2,mul_assoc,mul_assoc]
    exact ⟨mul_ne_zero hn h.1,rfl,rfl⟩
  obtain ⟨hy,hx,ht⟩ := Core.ratio_bounds D hs hz ho
  have h₁ : ∀ᶠ z : ℍ in atImInfty, val (B 1) z≠0 := by
    filter_upwards [heq,hy] with z h h'
    rw [h.2.2];exact mul_ne_zero h.1 h'
  have h₂ : Tendsto (fun z => val (B 0) z / val (B 1) z) atImInfty (𝓝 0) := by
    apply hx.congr'
    filter_upwards [heq] with z h
    rw [h.2.1,h.2.2,mul_div_mul_left _ _ h.1]
  have h₃ : Tendsto (fun z => val (B 2) z / val (B 1) z) atImInfty (𝓝 0) := by
    apply ht.congr'
    filter_upwards [heq] with z h
    rw [h.2.2,←div_div,div_self h.1,one_div]
  obtain ⟨A,n,hX,hY,hZ,hA⟩ := primitive B h₁ h₂ h₃
  refine ⟨A,?_,hX,hY,hZ⟩
  filter_upwards [heq,Core.escape D hs hz ho] with z h hu
  have hn : qt z ≠ 0 := Complex.exp_ne_zero _
  refine true_read D he hu ?_ ?_ ?_
  · change val (A 2) z ≠ 0
    rw [hA]
    exact div_ne_zero h.1 (pow_ne_zero _ hn)
  · change val (A 0) z=val (A 2) z*_
    rw [hA,hA,h.2.1,div_mul_eq_mul_div]
  · change val (A 1) z=val (A 2) z*_
    rw [hA,hA,h.2.2,div_mul_eq_mul_div]

end ReciprocalSums.EllipticCurves.FrobProof.Triples.Carrier
end

/-! A bounded holomorphic lift with periods in the fixed
lattice and rational coefficients in the marked differential suffices.
The existence of such a lift is *not* asserted, nor is its eigenproperty
a premise. The same lift works away from a single finite set. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open ReciprocalSums.ModularForms.Projector UpperHalfPlane Filter ReciprocalSums.Selmer
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.QSeries
open Center.Receiver.CM.Return.Landing
open scoped Classical

variable {M : ℕ} {L : PeriodPair} {a d : ℂ} {m : ℚ}
  (D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a d) (he : WP.lam L a d=(m:ℂ))
  {F : ℍ → ℂ} {b : ℕ → ℚ}

include he in
theorem modular_lift (hM : 1<M) (hf : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/D.r) F) (hz : b 0=0) (ho : b 1≠0) :
    ∃ K : ℕ, 0<K ∧ 2∣K ∧ M∣K ∧ supports m K ∧
      ∀ N : ℕ, 0<N → K∣N → ∃ δ:ℚ, δ ≠ 0 ∧ AxisPair.Modular (m:=m) D (N^2) 0 δ := by
  obtain ⟨A,hA⟩ := Carrier.integral_chart D he hM hf hs hz ho
  exact marked_source D he (by omega) hA hf hs hz (Core.no_const D he hs ho)

include he in
theorem hecke_lift (hM : 1<M) (hf : F∈lifted M L)
    (hs : series (fun n => (b n:ℂ)/D.r) F) (hz : b 0=0) (ho : b 1≠0) :
    ∃ T : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], T<p → defect m p F = 0 := by
  obtain ⟨A,hA⟩ := Carrier.integral_chart D he hM hf hs hz ho
  exact good_defect D he (by omega) hA hf hs hz

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end
