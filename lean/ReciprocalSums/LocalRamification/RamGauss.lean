import ReciprocalSums.LocalRamification.RamUnits

/-! Exact transfer of the primitive test to the vertical CM disk.
The same prime threshold works for every 2-adic embedding and height. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.QuadraticOrders Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]

open Return Velu ReciprocalSums.ComplexMultiplication.Analytic

private theorem plus_close {u v : K₂} (hu : ‖u‖<1) (hv : ‖v‖<1) :
    ‖u+v‖<1 := (norm_add_le_max _ _).trans_lt (max_lt hu hv)

private theorem pow_close {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v‖<1) (m : ℕ) : ‖u^m-v^m‖<1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show u^(m+1)-v^(m+1)=(u^m-v^m)*u + v^m*(u-v) by ring]
    exact plus_close (by rw [norm_mul,hu,mul_one];exact ih)
      (by rw [norm_mul,norm_pow,hv,one_pow,one_mul];exact h)

private theorem nearby {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v‖<1) {m : ℕ} (hh : ‖v^m-1‖<1) : ‖u^m-1‖<1 := by
  rw [← sub_add_sub_cancel (u^m) (v^m) 1]
  exact plus_close (pow_close hu hv h m) hh

private theorem push_unit {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v^2‖<1) {m : ℕ} (hh : ‖v^m-1‖<1) : ‖u^m-1‖<1 := by
  apply nearby hu (show ‖v^2‖=1 by rw [norm_pow,hv,one_pow]) h
  rw [←pow_mul,mul_comm 2 m,pow_mul]
  simpa only [one_pow] using pow_close (u:=v^m) (v:=1)
    (by rw [norm_pow,hv,one_pow]) norm_one hh 2

private theorem reflect {a t : K₂} (ha : ‖a‖=1) (ht : ‖t‖=1)
    (hs : (4096*t)^2=a*((a+48)*(4096*t)+4096)) : ‖a⁻¹-t‖<1 := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have he : a*(a*(a⁻¹-t))=2*a+(48*(a*t) - 4096*t^2) := by
    rw [mul_sub a (a⁻¹),mul_inv_cancel₀ hn]
    linear_combination (1/4096:K₂)*hs
  rw [←one_mul ‖a⁻¹-t‖,←ha,←norm_mul,←one_mul ‖a*(a⁻¹-t)‖,←ha,←norm_mul,he,ha]
  apply plus_close (by rw [norm_mul,two_norm,ha]; norm_num)
  rw [sub_eq_add_neg]
  apply plus_close
  · rw [norm_mul,norm_mul,ha,ht,mul_one,mul_one]
    exact forty_norm.trans_lt (by norm_num)
  rw [norm_neg,norm_mul,norm_pow,ht,Tate.dyadic_norm]
  norm_num

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))

include hσ in
private theorem floor_link [NeZero N] (hd : 2∣N) (hm : p%8=7)
    (J : (Ideal A)⁰) (hi : Clean J.val N) (u : ℤ_[2]ˣ) :
    ∃ z : K₂, Fingerprint p z ∧ ‖z⁻¹-σ (cusp (Lat o S.e J.val u 1))‖<1 := by
  let ι := ReciprocalSums.ComplexMultiplication.Analytic.embedding
  obtain ⟨T,ht⟩ := table_exists o π _ (ready o S hm hd J hi u 1) ι
  have hc := hi.smaller hd
  have he : cusp (Lat o S.e J.val u 1)=ι ((jm T)⁻¹) := by
    have h := ji_quotient T (by rw [ht.right];exact Tate.ne o S.e hd J hc u.isUnit 1)
    change cusp T.tgt.lattice.toAddSubgroup = _ at h
    rw [ht.right] at h
    exact h
  obtain ⟨heq,hj⟩ := step_j T o S hd J hc u 0 ht
  let a := σ (back S o J.val)
  let t := σ (seq S o J.val u 0)/4096
  have ha : ‖a‖=1 := by
    unfold a
    rw [back_as_next S o hm]
    exact h_unit S o hσ hd hm _
  have ht₀ : ‖t‖=1 := vertical_unit S o hσ hd hm J hc u.isUnit 0
  have hq : ‖σ (cusp (Lat o S.e J.val u 1))-t‖ ≤ 1/256 := by
    rw [he,hj]
    simp only [map_inv₀,map_div₀,map_pow,map_add,map_ofNat,heq]
    exact (unit_formula ht₀).2
  have hs := (starts S o hd hm J hc u.isUnit).map σ
  have hz : 4096*t=σ (seq S o J.val u 0) := by unfold t; ring
  have hr := reflect ha ht₀ (by rw [hz]; exact hs)
  refine ⟨a,back_marked S o hσ hd hm J,?_⟩
  rw [←sub_add_sub_cancel a⁻¹ t]
  apply plus_close hr
  rw [norm_sub_rev]
  exact hq.trans_lt (by norm_num)

include hσ in
theorem bottom [NeZero N] (hd : 2∣N) (hm : p%8=7)
    (I : Ideal A) (hi : Clean I 2) (u : ℤ_[2]ˣ) :
    ∃ z : K₂, Fingerprint p z ∧ ‖z⁻¹-σ (cusp (Lat o S.e I u 1))‖<1 := by
  obtain ⟨x,hx,he⟩ := hi.residue (Head.part π hd)
  let J : (Ideal A)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero (by
    intro he'
    rw [he'] at hx
    have hz : x=0 := hx
    rw [hz,map_zero] at he
    exact zero_ne_one he)⟩
  have hh : Lat (lower_orientation o hd) (lower_at S hd).e J.val u 1 =
      Lat o S.e I u 1 := by
    unfold Tate.Lat
    rw [lower_H o S hd J.val u 1]
    rfl
  rw [←hh]
  exact floor_link (lower_at S hd) (lower_orientation o hd) (σ:=σ) hσ dvd_rfl hm J hi u

include hσ in
private theorem descend [NeZero N] (hd : 2∣N) (hm : p%8=7)
    (I : Ideal A) (hi : Clean I 2) (u : ℤ_[2]ˣ) (m k : ℕ)
    (ht : ‖σ (cusp (Lat o S.e I u (k+1)))^m-1‖<1) :
    ‖σ (cusp (Lat o S.e I u 1))^m-1‖<1 := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    apply ih
    have hv : ‖σ (cusp (Lat o S.e I u (k+2)))‖=1 :=
      AxisPair.Drift.point_norm o S hσ hm hd (⟨I,hi⟩,u) k
    have H := (down_step o S hσ hm hd I hi u k).trans_lt (by norm_num : (1:ℝ)/16 < 1)
    have hu : ‖σ (cusp (Lat o S.e I u (k+1)))‖=1 := by
      have hlt : ‖σ (cusp (Lat o S.e I u (k+1))) -
          σ (cusp (Lat o S.e I u (k+2)))^2‖ < ‖σ (cusp (Lat o S.e I u (k+2)))^2‖ := by
        rw [norm_pow,hv,one_pow]
        exact H
      have hh := norm_add_eq_max_of_norm_ne_norm hlt.ne
      rw [sub_add_cancel,max_eq_right hlt.le,norm_pow,hv,one_pow] at hh
      exact hh
    exact push_unit hu hv H ht

open Polynomial in
theorem vertical_uniform {P : ℤ[X]} (hP : P.map (Int.castRingHom (ZMod 2))≠0) :
    ∃ B : ℕ, ∀ {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
      [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
      (S : DyadicAt p π) (o : Oriented A f)
      [Ring.HasFiniteQuotients A] [Fact p.Prime]
      [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [NeZero N]
      {σ : ℂ →+* K₂}, (∀ a, σ (o.i a) = incl (S.e a)) → B<p → 2∣N → p%8=7 →
      ∀ (I : Ideal A), Clean I 2 → ∀ (u : ℤ_[2]ˣ) (k : ℕ),
      ‖P.eval₂ (Int.castRingHom K₂) (σ (cusp (Lat o S.e I u (k+2))))‖=1 := by
  obtain ⟨m,hm,g⟩ := modulus hP
  obtain ⟨B,h⟩ := exclude m hm
  refine ⟨B,?_⟩
  intro A _ _ _ _ p N π f S o _ _ _ _ _ σ hσ hp hd h₀ I hi u k
  have hv := AxisPair.Drift.point_norm o S hσ h₀ hd (⟨I,hi⟩,u) k
  refine le_antisymm (AxisPair.Drift.integral P hv) (le_of_not_gt ?_)
  intro hbad
  obtain ⟨z,hz,hdist⟩ := bottom S o hσ hd h₀ I hi u
  have hu : ‖z‖=1 := by
    obtain ⟨_,x,_,rfl,hx,_⟩ := hz
    exact hx 0
  have hw : ‖z⁻¹‖=1 := by rw [norm_inv,hu,inv_one]
  have hf := descend S o hσ hd h₀ I hi u m (k+1) (g _ hv hbad)
  have hv₀ : ‖σ (cusp (Lat o S.e I u 1))‖=1 := by
    have hl : ‖z⁻¹ - σ (cusp (Lat o S.e I u 1))‖ < ‖z⁻¹‖ := by rw [hw];exact hdist
    rw [norm_sub_rev] at hl
    have ht := norm_add_eq_max_of_norm_ne_norm hl.ne
    rw [sub_add_cancel,max_eq_right hl.le,hw] at ht
    exact ht
  have hlt := nearby hw hv₀ hdist hf
  have hn : z^m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hu];norm_num))
  rw [inv_pow,← one_div,div_sub_one hn,norm_div,norm_pow,hu,one_pow,div_one,norm_sub_rev] at hlt
  exact (h p hp Fact.out z hz).not_gt hlt

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
