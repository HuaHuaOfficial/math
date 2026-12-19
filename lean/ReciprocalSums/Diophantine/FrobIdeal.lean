import ReciprocalSums.TraceOrbits.Orbit
import ReciprocalSums.Diophantine.SignedTorsion

/-! An effective principal divisor test on the actual Legendre curve,
over an arbitrary field.  Multiplicities are allowed.  A witness and its
image by the involution have to vanish to the claimed orders; a single
polynomial degree bound then proves equality, not merely inclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof
open ReciprocalSums.TraceMatrices WeierstrassCurve Affine Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {m : k} {ι : Type}

def xx : Points m → k
  | .zero => 0
  | .some x _ _ => x

def yy : Points m → k
  | .zero => 0
  | .some _ y _ => y

def localI (P : Points m) := pointIdeal m (xx P) (yy P)

abbrev constC (m : k) : k →+* (E m).CoordinateRing := (ringMap m).comp C

lemma affine (P : Points m) (hp : P ≠ 0) : (E m).Nonsingular (xx P) (yy P) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ h => exact h

lemma reconstruct (P : Points m) (hp : P ≠ 0) :
    Point.some (xx P) (yy P) (affine P hp) = P := by
  cases P with
  | zero => exact (hp rfl).elim
  | some => rfl

@[simp] lemma xx_neg (P : Points m) : xx (-P) = xx P := by cases P <;> rfl

@[simp] lemma yy_neg (P : Points m) : yy (-P) = -yy P := by
  cases P with
  | zero => exact (neg_zero).symm
  | some x y h => exact neg_y m x y

theorem local_mem (P : Points m) :
    ringMap m X - constC m (xx P) ∈ localI P ∧
    ordinate m - constC m (yy P) ∈ localI P := by
  have h := And.intro
    (hole_mem_left (ringMap m (X-C (xx P))) (ringMap m (C (yy P))) (ordinate m))
    (hole_mem_right (ringMap m (X-C (xx P))) (ringMap m (C (yy P))) (ordinate m))
  rw [point_ideal,eval_C,map_sub] at h
  exact h

private theorem coprime_aux {R : Type*} [CommRing R] (c : k →+* R) {I J : Ideal R}
    (u : R) {x y : k} (hx : u-c x ∈ I) (hy : u-c y ∈ J) (hne : x≠y) :
    IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq,Ideal.eq_top_iff_one]
  have h : c (y-x) ∈ I ⊔ J := by
    rw [map_sub,show c y-c x=(u-c x)-(u-c y) by abel]
    exact (I ⊔ J).sub_mem (Ideal.mem_sup_left hx) (Ideal.mem_sup_right hy)
  have e : c ((y-x)⁻¹)*c (y-x)=1 := by
    rw [←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),map_one]
  rw [←e]
  exact Ideal.mul_mem_left _ _ h

theorem coprime {P Q : Points m} (hp : P ≠ 0) (hq : Q ≠ 0) (hn : P ≠ Q) :
    IsCoprime (localI P) (localI Q) := by
  by_cases hx : xx P = xx Q
  · have hy : yy P ≠ yy Q := by
      intro hy
      apply hn
      exact (reconstruct P hp).symm.trans
        (((Point.some.injEq ..).mpr ⟨hx,hy⟩).trans (reconstruct Q hq))
    exact coprime_aux (constC m) _ (local_mem P).2 (local_mem Q).2 hy
  exact coprime_aux (constC m) _ (local_mem P).1 (local_mem Q).1 hx

lemma local_norm {P : Points m} (hp : P ≠ 0) :
    localI (-P) * localI P = Ideal.span {ringMap m (X-C (xx P))} := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ h => exact CoordinateRing.XYIdeal_neg_mul h

theorem reflect_dvd {P Q : k[X]} (h : ringMap m P ∣ ringMap m Q) : P∣Q := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨u,v,huv⟩ := CoordinateRing.exists_smul_basis_eq z
  rw [←huv,mul_comm] at hz
  have h := CoordinateRing.smul_basis_mul_C (W':=E m) P u v
  have he : (u*P-Q) • (1:(E m).CoordinateRing) + (v*P) • ordinate m = 0 := by
    rw [sub_smul,sub_add_eq_add_sub]
    change ((u*P) • (1:(E m).CoordinateRing) + (v*P) • CoordinateRing.mk (E m) X) - _ = 0
    rw [←h]
    rw [CoordinateRing.smul Q,mul_one]
    exact sub_eq_zero.mpr hz.symm
  exact ⟨u,((sub_eq_zero.mp (CoordinateRing.smul_basis_eq_zero he).1).symm.trans (mul_comm ..))⟩

variable [Fintype ι] {P : ι → Points m} {z z' : (E m).CoordinateRing}
  {G : k[X]}

private theorem principal_univ (hp : ∀ i, P i ≠ 0) (hz : z ≠ 0)
    (he : (∏ i, localI (P i)) = Ideal.span {z}) :
    ∑ i,P i = 0 := by
  rcases isEmpty_or_nonempty ι with e | hj
  · have : IsEmpty ι := e; simp
  let j : ι := Classical.choice hj
  have h := ReciprocalSums.TraceOrbits.principal_sum (x:=fun i => xx (P i)) (y:=fun i => yy (P i)) (univ.erase j)
    (fun i => affine (P i) (hp i)) (affine (P j) (hp j)) hz
  have eq := h (by
    change (∏ i ∈ univ.erase j, localI (P i)) * localI (P j) = _
    rwa [prod_erase_mul _ _ (mem_univ j)])
  rw [←sum_erase_add _ _ (mem_univ j)]
  refine Eq.trans ?_ eq
  exact congrArg₂ (·+·)
    (sum_congr rfl (fun i _ => (reconstruct (P i) (hp i)).symm))
    (reconstruct (P j) (hp j)).symm

private theorem principal_weight (w : ι → ℕ) (hp : ∀ i, P i ≠ 0) (hz : z ≠ 0)
    (he : (∏ i, localI (P i) ^ (w i)) = Ideal.span {z}) :
    ∑ i,w i • P i = 0 := by
  have eh := principal_univ (P:=fun s : Σ i, Fin (w i) => P s.1) (fun i => hp i.1)
    hz (by simpa only [Fintype.prod_sigma,prod_const,card_univ,Fintype.card_fin] using he)
  simpa only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin] using eh

private theorem in_product (w : ι → ℕ) (hp : ∀ i, P i ≠ 0)
    (hi : Function.Injective P) (h : ∀ i, z ∈ localI (P i) ^ w i) :
    Ideal.span {z} ≤ ∏ i, localI (P i) ^ w i := by
  rw [Ideal.span_singleton_le_iff_mem,Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · exact Ideal.mem_iInf.mpr fun i => Ideal.mem_iInf.mpr fun _ => h i
  intro i _ j _ hn
  exact (coprime (hp i) (hp j) (hi.ne hn)).pow

private theorem times_negative (w : ι → ℕ) (hp : ∀ i, P i ≠ 0) :
    (∏ i,localI (-P i)^w i) * (∏ i,localI (P i)^w i) =
    Ideal.span {ringMap m (∏ i,(X-C (xx (P i)))^w i)} := by
  rw [←prod_mul_distrib,map_prod,←Ideal.prod_span_singleton]
  apply prod_congr rfl
  intro i _
  rw [←mul_pow,local_norm (hp i),Ideal.span_singleton_pow,map_pow]

theorem force_sum (w : ι → ℕ) (hp : ∀ i, P i ≠ 0) (hi : Function.Injective P)
    (h : ∀ i, z ∈ localI (P i) ^ w i) (h' : ∀ i, z' ∈ localI (-P i) ^ w i)
    (hprod : z'*z = ringMap m G) (hg : G ≠ 0) (hd : G.natDegree ≤ ∑ i,w i) :
    ∑ i,w i • P i = 0 := by
  have hz : z'*z ≠ 0 := by
    rw [hprod]
    exact (map_ne_zero_iff _ (ringMap_inj m)).mpr hg
  have hz' := left_ne_zero_of_mul hz
  have h₁ := in_product w hp hi h
  have h₂ := in_product (P:=fun i => -P i) w (fun i => neg_ne_zero.mpr (hp i))
    (fun _ _ e => hi (neg_injective e)) h'
  let Q := ∏ i,(X-C (xx (P i)))^w i
  have hdeg : Q.natDegree = ∑ i,w i := by
    unfold Q
    rw [natDegree_prod_of_monic univ (fun i => (X-C (xx (P i)))^w i)
        (fun i _ => (monic_X_sub_C _).pow _)]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  have hdiv : Q ∣ G := by
    apply reflect_dvd (m:=m)
    have hs := Ideal.mul_mono h₂ h₁
    rw [times_negative w hp,Ideal.span_singleton_mul_span_singleton,hprod,
      Ideal.span_singleton_le_span_singleton] at hs
    exact hs
  have hw : G ∣ Q := (associated_of_dvd_of_natDegree_le hdiv hg (hd.trans hdeg.symm.le)).dvd'
  refine principal_weight w hp (right_ne_zero_of_mul hz) (le_antisymm ?_ h₁)
  apply (Ideal.span_singleton_mul_right_mono hz').mp
  refine (Ideal.mul_mono_left h₂).trans ?_
  rw [times_negative w hp,Ideal.span_singleton_mul_span_singleton,hprod,
    Ideal.span_singleton_le_span_singleton]
  exact map_dvd (ringMap m) hw

end ReciprocalSums.EllipticCurves.FrobProof
