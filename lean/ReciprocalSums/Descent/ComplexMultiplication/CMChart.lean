import ReciprocalSums.Descent.ComplexMultiplication.CMInvariant

/-! The reciprocal j-invariant is a function of the lattice
pair up to homothety. It is the same function in the algebraic table
and at the analytic cusp, with no choice of orientation of E[2]. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic PeriodPair Velu Tate EisensteinSeries
open scoped Classical nonZeroDivisors

def gtwo (L : AddSubgroup ℂ) : ℂ := 60 * ∑' z : L, ((z:ℂ)^4)⁻¹

theorem gtwo_hom (L : AddSubgroup ℂ) {c : ℂ} (hn : c ≠ 0) :
    gtwo (scale c L) * c^4 = gtwo L := by
  let m (z : L) : scale c L := ⟨c*z,⟨z,z.2,rfl⟩⟩
  have bij : Function.Bijective m := by
    constructor
    · intro z w h
      exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val h))
    rintro ⟨z,v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  let e := Equiv.ofBijective m bij
  rw [gtwo,gtwo,← e.tsum_eq,mul_assoc,←tsum_mul_right]
  apply congrArg ((60:ℂ)*·)
  apply tsum_congr
  intro z
  change ((c * (z:ℂ)) ^ 4)⁻¹ * c^4 = _
  rw [mul_pow,mul_inv,mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ hn),one_mul]

def cusp (L : AddSubgroup ℂ) :=
  ((2*(Real.pi:ℂ))^12 * Delta L) / (1728 * gtwo L ^ 3)

theorem cusp_scale (L : AddSubgroup ℂ) {c : ℂ} (hn : c ≠ 0) :
    cusp (scale c L) = cusp L := by
  unfold cusp
  rw [← mul_div_mul_right _ _ (pow_ne_zero 12 hn),mul_assoc,Delta_homogeneous c hn,
    mul_assoc (1728:ℂ),show gtwo (scale c L)^3*c^12=(gtwo (scale c L)*c^4)^3 by ring,gtwo_hom L hn]

def ji : PairClass → ℂ := Quotient.lift (fun Q : Pair => cusp Q.2) (by
  rintro P Q ⟨c,hc,_,h⟩
  change cusp P.2 = cusp Q.2
  rw [←h,cusp_scale P.2 hc])

variable {ι : AA →+* ℂ} {N n k p q : ℕ} (T : Tables ι N)

theorem chart {L : PeriodPair} (C : Chart L.lattice.toAddSubgroup) :
    cusp L.lattice.toAddSubgroup =
      ModularForm.discriminant C.z / (ModularForm.E₄ C.z)^3 := by
  have hg2 : L.g₂*C.w^4 = 4/3 * (Real.pi:ℂ)^4 * ModularForm.E₄ C.z := by
    rw [PeriodPair.g₂,mul_assoc,WD.scale_G C 4 (by decide),Nat.cast_ofNat,riemannZeta_four]
    unfold ModularForm.E₄
    ring
  have hp : (2*(Real.pi:ℂ))^12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  change ((2*(Real.pi:ℂ))^12 * Delta L.lattice.toAddSubgroup) / (1728 * L.g₂^3) = _
  rw [←mul_div_mul_right _ _ (pow_ne_zero 12 C.nw),mul_assoc,
      Delta_chart C,Chart.value,div_mul_cancel₀ _ (pow_ne_zero 12 C.nw),mul_assoc (1728:ℂ),
      show L.g₂^3*C.w^12=(L.g₂*C.w^4)^3 by ring,hg2,
      show 1728*(4/3 * (Real.pi:ℂ)^4 * ModularForm.E₄ C.z)^3 =
         (2*(Real.pi:ℂ))^12 * ModularForm.E₄ C.z^3 by ring,
      mul_div_mul_left _ _ hp]

theorem presented {L : PeriodPair} {a b : ℂ} (m : WP.Mark L a b)
    (hd : Delta L.lattice.toAddSubgroup ≠ 0) :
    let y := WP.lam L a b
    cusp L.lattice.toAddSubgroup = (16*y^2*(1-y)^2)/(16*(1-y+y^2))^3 := by
  intro y
  let w := ℘[L] b-℘[L] a
  have hn : w≠0 := sub_ne_zero.mpr m.ba
  have hy : w^2*y = WD.res L a := mul_div_cancel₀ _ (pow_ne_zero 2 hn)
  have hx : w*(1+y) = -WD.lin L a := by
    apply mul_left_cancel₀ hn
    have hq : w^2 + WD.lin L a*w + WD.res L a = 0 := m.quad
    linear_combination hq + hy
  have g : 3*L.g₂=4*w^2*(1-y+y^2) := by
    rw [show 4*w^2*(1-y+y^2)=4*((w*(1+y))^2-3*(w^2*y)) by ring,hx,hy]
    unfold WD.lin WD.res
    ring
  have d : WD.disc L = 16*y^2*(1-y)^2*w^6 := by
    rw [WD.factor m.na m.ta,←hy,show WD.lin L a= -(w*(1+y)) by rw [hx,neg_neg]]
    ring
  have h₄ : 1728 * L.g₂^3 = (16*(1-y+y^2))^3*w^6 := by
    rw [show 1728*L.g₂^3=64*(3*L.g₂)^3 by ring,g]
    ring
  change ((2*(Real.pi:ℂ))^12 * Delta L.lattice.toAddSubgroup) / (1728 * L.g₂^3) = _
  rw [←WD.of_ne hd,d,h₄,mul_div_mul_right _ _ (pow_ne_zero _ hn)]

theorem ji_quotient (hd : Delta T.tgt.lattice.toAddSubgroup ≠ 0) :
    ji T.point = ι ((jm T)⁻¹) := by
  change cusp T.tgt.lattice.toAddSubgroup = _
  rw [presented (WP.standard _) hd]
  dsimp only [jm]
  rw [WeierstrassCurve.j_eq,ReciprocalSums.EllipticCurves.discriminant,c4]
  simp only [map_inv₀,map_mul,map_sub,map_pow,map_add,map_one,map_ofNat,T.bot.eq]
  simp [div_eq_mul_inv,mul_comm]

open ReciprocalSums.QuadraticOrders
variable {R : Type} [CommRing R] {f : Form p N} (o : Oriented R f)
    {π : R →+* ZMod N} [NeZero N] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : DyadicAt p π) [Fact p.Prime] [Ring.HasFiniteQuotients R]

theorem same_ji (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : U n) (H : Marked o π (descendant o S.e J.val u (n+2)) T) :
    ji T.point = ι ((jm T)⁻¹) := by
  apply ji_quotient
  rw [H.right]
  exact Tate.ne o S.e hd J hi (lift u).isUnit (n+2)

variable [CharZero R] {σ : ℂ →+* ℂ_[2]} (hσ : ∀ z, σ (o.i z) = incl (S.e z))
    [Algebra.IsQuadraticExtension ℤ R] [Module.Finite ℤ R]
include hσ

theorem crossed (hm : p%8=7) (hd : 2∣N) (D : Fibre S.e o n)
    (B : Reps R N q) (j : Disk R n) :
    ‖σ (ji (D.genuine π B j))‖ = 1 ∧
    C8 (etaSum S o B (eisLog σ) j) (σ (ji (D.genuine π B j))) := by
  obtain ⟨τ,hτ,_,hh,_⟩ := old_detector S hm hd D B ReciprocalSums.ComplexMultiplication.Analytic.embedding
  have hi := (B.hN j.1).smaller hd
  have hw := hτ j (n+2)
  rw [←(hh j).1,same_ji _ o S hd (B.rep j.1) hi j.2 hw,map_inv₀,map_inv₀]
  obtain ⟨_,he,hc⟩ := test _ o S hσ hm hd (B.rep j.1) hi j.2 hw
  exact ⟨by rw [norm_inv,he,inv_one],hc⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
