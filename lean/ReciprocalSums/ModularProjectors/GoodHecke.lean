import ReciprocalSums.ModularProjectors.GoodExtract

/-! The true branch sum at a good prime. A Hecke relation
up to translation in the marked elliptic group may be restricted
to the cusp germ; no inverse of its integer multiplier is used there. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
noncomputable section

namespace ReciprocalSums.ModularForms.Projector
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open ReciprocalSums.EllipticCurves.TateImage
open UpperHalfPlane Filter Function.Periodic
open scoped Classical Real Topology

variable {F : ℍ → ℂ} {b : ℕ → ℂ} {m : ℚ} {q : ℕ}

/-- No holomorphy, growth or cusp regularity is demanded separately. -/
theorem series.limit (h : series b F) : Tendsto F atImInfty (𝓝 (b 0)) := by
  apply tendsto_atImInfty_of_hasSum_qExpansion (c:=b) (show (0:ℝ)<1 by norm_num)
  intro z
  simpa only [smul_eq_mul,qParam,Complex.ofReal_one,div_one,qt] using h z

theorem series.tail (h : series b F) :
    series (fun n => b (n+1)) (fun z => (F z-b 0)/qt z) := by
  intro z
  have ht := (hasSum_nat_add_iff' 1).mpr (h z)
  rw [Finset.sum_range_one,pow_zero,mul_one] at ht
  refine (ht.div_const (qt z)).congr_fun (fun n => ?_)
  rw [pow_succ,←mul_assoc,mul_div_cancel_right₀ _ (show qt z ≠ 0 from Complex.exp_ne_zero _)]

theorem series.zero (h : series b F) (he : ∀ᶠ z : ℍ in atImInfty, F z = 0)
    (n : ℕ) : b n = 0 := by
  induction n generalizing F b with
  | zero => exact tendsto_nhds_unique h.limit (tendsto_const_nhds.congr'
      (show (fun _ : ℍ => (0:ℂ)) =ᶠ[atImInfty] F from he.mono (fun _ he => he.symm)))
  | succ n ih =>
    have hc : b 0 = 0 := tendsto_nhds_unique h.limit (tendsto_const_nhds.congr'
      (show (fun _ : ℍ => (0:ℂ)) =ᶠ[atImInfty] F from he.mono (fun _ he => he.symm)))
    refine ih h.tail ?_
    filter_upwards [he] with z hz
    rw [hz,hc,sub_zero,zero_div]

theorem series.rigid (h : series b F) (L : PeriodPair) {c : ℂ}
    (hc : ∀ᶠ z : ℍ in atImInfty, F z - c ∈ L.lattice) {n : ℕ} (hn : n ≠ 0) :
    b n = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk]
  refine h.tail.zero ?_ k
  have hi := (h.limit.sub_const c) (L.compl_lattice_sdiff_singleton_mem_nhds (b 0-c))
  filter_upwards [hi,hc] with z hz he
  have heq : F z - c = b 0 - c := by
    by_contra hne
    exact hz ⟨he,hne⟩
  rw [sub_left_inj.mp heq,sub_self,zero_div]

def node (q : ℕ) [Fact q.Prime] (i : Option (Fin q)) (z : ℍ) : ℍ :=
  ⟨branch q z i,branch_pos z i⟩

def wave (m : ℚ) (q : ℕ) [Fact q.Prime] (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if q∣n then b (n/q) else 0) + (q:ℂ)*b (q*n) - (pointTrace m q:ℂ)*b n

def defect (m : ℚ) (q : ℕ) [Fact q.Prime] (F : ℍ → ℂ) (z : ℍ) : ℂ :=
  (∑ i, F (node q i z)) - pointTrace m q • F z

theorem series.hecke (h : series b F) (m : ℚ) (q : ℕ) [Fact q.Prime] :
    series (wave m q b) (defect m q F) := by
  intro z
  have hp := (Fact.out : q.Prime).pos
  have hn : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne'
  have hj : Function.Injective (fun n : ℕ => q*n) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  have hc (n : ℕ) (he : n∉Set.range (fun i : ℕ => q*i)) : ¬ q ∣ n :=
    fun h => let ⟨j,hj⟩ := h; he ⟨j,hj.symm⟩
  have hb : qt (node q none z) = (qt z)^q := by
    change Complex.exp (2*π*Complex.I*((q:ℂ)*z)) = _
    rw [qt,←Complex.exp_nat_mul];congr 1;ring
  have ha : HasSum (fun n : ℕ => (if q∣n then b (n/q) else 0)*(qt z)^n)
      (F (node q none z)) := by
    refine (hj.hasSum_iff (fun n he => ?_)).mp ?_
    · rw [ite_eq_right (hc n he),zero_mul]
    refine (h _).congr_fun (fun n => ?_)
    simp only [Function.comp_apply,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hp,
      hb,pow_mul (qt z) q n]
  let w : ℍ := ⟨(z:ℂ)/q,by
    rw [Complex.div_natCast_im]
    exact div_pos z.im_pos (by exact_mod_cast hp)⟩
  have he (i : Fin q) : node q (.some i) z = shift i w := by
    apply UpperHalfPlane.ext
    exact add_div _ _ _
  have ht : (qt w)^q = qt z := by
    rw [qt,qt,←Complex.exp_nat_mul]
    congr 1
    change (q:ℂ)*(2*π*Complex.I*((z:ℂ)/q)) = _
    field_simp <;> ring
  have hd : HasSum (fun n : ℕ => ((q:ℂ)*b (q*n)) * (qt z)^n) (Projector.packet q F w) := by
    let f := fun n => if q ∣ n then (q:ℂ)*(b n*(qt w)^n) else 0
    refine ((hj.hasSum_iff (f:=f) ?_).mpr (h.packet hp.ne' w)).congr_fun ?_
    · intro n hr;exact ite_eq_right (hc n hr)
    intro n
    simp only [f,Function.comp_apply,dvd_mul_right,ite_true,pow_mul,ht,mul_assoc]
  rw [defect,Fintype.sum_option,zsmul_eq_mul]
  simp only [he]
  refine ((ha.add hd).sub ((h z).mul_left (pointTrace m q:ℂ))).congr_fun ?_
  intro n
  simp only [wave,sub_mul,add_mul,mul_assoc]

end ReciprocalSums.ModularForms.Projector
