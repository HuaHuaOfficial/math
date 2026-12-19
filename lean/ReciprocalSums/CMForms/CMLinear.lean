import ReciprocalSums.CMForms.CMAlpha
import ReciprocalSums.KummerTheory.Labels

/-! Rigidity for marked lattices without any claim of
class-field reciprocity: λ and an exact differential square determine
the lattice and both half-period residues, not just its isomorphism
class. All scales below are actual complex numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Rigid
open PeriodPair Filter ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Topology Classical
variable {L M : PeriodPair} {a b c d α : ℂ}

/-- The displaced pole must be a pole, even between different pairs
of periods, provided the autonomous second-order ODE is the same. -/
theorem pole (hg : L.g₂ = M.g₂) (ha : a∉L.lattice) (hc : c∉M.lattice)
    (hx : ℘[L] a=℘[M] c) (hy : ℘'[L] a=℘'[M] c) : a-c∈L.lattice := by
  have h : c+(a-c) ∉ L.lattice := by simpa using ha
  obtain ⟨h₁,h₂⟩ := WP.shift_a L h
  have hv := WP.ode M hc
  rw [←hg] at hv
  have he := WP.unique h₁ h₂ (M.analyticOnNhd_weierstrassP _ hc)
    (M.analyticOnNhd_derivWeierstrassP _ hc) (WP.shift_ode L h) hv
    (by simpa using hx) (by simpa using hy)
  have hp := WP.spread (WP.shift_m L (a-c)) M.meromorphic_weierstrassP
    (he.filter_mono nhdsWithin_le_nhds) 0
  by_contra hno
  have h₃ := (WP.shift_a L (z:=0) (w:=a-c) (by simpa using hno)).1.continuousAt
  have hw : ContinuousAt (fun t : ℂ => t^2*℘[L] (t+(a-c))) 0 :=
    (continuousAt_id.pow 2).mul h₃
  have hf := (hw.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (WP.pol_a M).continuousAt).mp
    (show (fun t => t^2*℘[L] (t+(a-c))) =ᶠ[𝓝[≠] 0] WP.pol M by
      filter_upwards [hp,self_mem_nhdsWithin] with t ht ht'
      rw [ht,WP.pol_nb M ht'])
  simpa [WP.pol_zero] using hf.eq_of_nhds

theorem periods (hg : L.g₂ = M.g₂) (ha : a∉L.lattice) (hc : c∉M.lattice)
    (ht : a+a∈L.lattice) (ht' : c+c∈M.lattice) (hx : ℘[L] a=℘[M] c) :
    M.lattice ≤ L.lattice := by
  have h₀ := pole hg ha hc hx (by rw [WP.zero_two L ht,WP.zero_two M ht'])
  intro z hz
  have h₁ : c-z∉M.lattice := by
    intro h; apply hc; simpa using M.lattice.add_mem h hz
  have h₂ : c-z+(c-z)∈M.lattice := by
    rw [show c-z+(c-z)=c+c-(z+z) by ring]
    exact M.lattice.sub_mem ht' (M.lattice.add_mem hz hz)
  have he : ℘[M] c=℘[M] (c-z) := WP.eq_of_period M (by simpa using hz)
  have hh := pole hg ha h₁ (hx.trans he) (by rw [WP.zero_two L ht,WP.zero_two M h₂])
  exact (show a-(c-z)-(a-c)=z by ring) ▸ L.lattice.sub_mem hh h₀

theorem equal (D : WP.Mark L a b) (E : WP.Mark M c d)
    (hl : WP.lam L a b = WP.lam M c d)
    (hs : ℘[L] b-℘[L] a = ℘[M] d-℘[M] c) :
    L.lattice=M.lattice ∧ a-c∈L.lattice ∧ b-d∈L.lattice := by
  obtain ⟨D₁⟩ := Mark.exists_of_periods D.na D.nb D.ta D.tb D.ba
  obtain ⟨E₁⟩ := Mark.exists_of_periods E.na E.nb E.ta E.tb E.ba
  have he := D₁.trace
  rw [hl,E₁.trace,hs] at he
  have hn := sub_ne_zero.mpr E.ba
  have hx : ℘[L] a=℘[M] c := by
    have h := (div_left_inj₀ hn).mp he
    linear_combination h/3
  have hy : ℘[L] b=℘[M] d := by linear_combination hs + hx
  unfold WP.lam at hl
  rw [hs,hx] at hl
  have hg : L.g₂=M.g₂ := by
    have h := (div_left_inj₀ (pow_ne_zero 2 hn)).mp hl
    linear_combination -4*h
  refine ⟨le_antisymm (periods hg.symm E.na D.na E.ta D.ta hx.symm)
      (periods hg D.na E.na D.ta E.ta hx),?_,?_⟩
  · exact pole hg D.na E.na hx (by rw [WP.zero_two L D.ta,WP.zero_two M E.ta])
  · exact pole hg D.nb E.nb hy (by rw [WP.zero_two L D.tb,WP.zero_two M E.tb])

theorem scaled (D : WP.Mark L a b) (E : WP.Mark M c d) (ha:α≠0)
    (hl : WP.lam L a b = WP.lam M c d)
    (hs : ℘[L] b-℘[L] a = α^2*(℘[M] d-℘[M] c)) :
    (∀ z:ℂ, α*z∈M.lattice ↔ z∈L.lattice) ∧
      α*a-c∈M.lattice ∧ α*b-d∈M.lattice := by
  let P := pull M α ha
  have he : ∀z:ℂ, α*z∈M.lattice ↔ z∈P.lattice := pull_iff M ha
  have hu : α*(c/α)=c := mul_div_cancel₀ _ ha
  have hv : α*(d/α)=d := mul_div_cancel₀ _ ha
  have H : WP.Mark P (c/α) (d/α) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [←he,hu];exact E.na
    · rw [←he,mul_add,hu];exact E.ta
    · rw [←he,hv];exact E.nb
    · rw [←he,mul_add,hv];exact E.tb
    · rw [←he,mul_sub,hu,hv];exact E.sep
  have hE : WP.Mark M (α*(c/α)) (α*(d/α)) := by rw [hu,hv];exact E
  have hh := WP.similar_lam ha he H hE
  rw [hu,hv] at hh
  have hs' : ℘[L] b-℘[L] a = ℘[P] (d/α)-℘[P] (c/α) := by
    rw [←WP.similarP ha he,←WP.similarP ha he,hu,hv,←mul_sub]
    exact hs
  obtain ⟨hlat,hd₁,hd₂⟩ := equal D H (hl.trans hh) hs'
  have hlat' : ∀ z:ℂ, α*z∈M.lattice ↔ z∈L.lattice := by
    rw [hlat]
    exact he
  refine ⟨hlat',?_,?_⟩
  · simpa only [mul_sub,hu] using (hlat' _).mpr hd₁
  · simpa only [mul_sub,hv] using (hlat' _).mpr hd₂

end ReciprocalSums.ComplexMultiplication.Analytic.Rigid
end


/-! Exact multiplicative leading factor of a marked odd isogeny.
This is not just the marked value λ.  It recovers the square of
the scale of the quotient, which is needed after conjugating all
the algebraic coordinates on the source. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.EllipticCurves.Center.Receiver PeriodPair Finset
open scoped Classical

variable {J : Type*} [AddCommGroup J] [Fintype J]
variable {K R : Type*} [Field K] [Field R]
  {L M : PeriodPair} {a b : ℂ}

def leading (m : K) (v : J → K) :=
  old m 1 v / (∏ i ∈ univ.erase (0:J), v i)

theorem map_leading (f : K →+* R) {v : J → K} {v' : J → R}
    (hv : ∀ i : J, i≠0 → f (v i)=v' i) (m : K) :
    f (leading m v) = leading (f m) v' := by
  rw [leading,map_div₀,map_old f hv,map_one,leading,map_prod]
  exact congrArg (old (f m) 1 v' / ·) (prod_congr rfl fun i hi => hv i (mem_erase.mp hi).1)

namespace Cover
variable (C : Cover L M J) (H : Mark L a b) {N : ℕ} (ho : Odd N)
    (ht : ∀ i : J, N • i=0)

include H ho ht in
theorem first_term (HM : Mark M a b) :
    leading (WP.lam L a b) (fun j => WP.x L a b (C.rep j)) * (℘[L] b-℘[L] a) =
      ℘[M] b-℘[M] a := by
  let s := univ.erase (0:J)
  let r := ∏ j ∈ s, WP.x L a b (C.rep j)
  let e := ℘[L] b-℘[L] a
  have he : e≠0 := sub_ne_zero.mpr H.hd
  have hu : Fintype.card J = s.card+1 :=
    by simpa only [s,card_univ] using
      (Finset.card_erase_add_one (s:=univ) (mem_univ (0:J))).symm
  have hp : (∏ i : J, WP.x L a b (b+C.rep i)) * e =
      r * (℘[M] b-℘[M] a) := by
    unfold r
    simp only [WP.x,prod_div_distrib,prod_const,card_univ]
    rw [←numerator, C.product a HM.ha HM.hb]
    have hs : C.rest a 0 = ∏ i ∈ s, (℘[L] (C.rep i)-℘[L] a) := by
      simp only [rest,s,zero_add]
    rw [hs,hu,pow_succ]
    unfold e at *
    field_simp
  have hr : r≠0 := by
    intro hz
    apply mul_ne_zero (C.nonvanishing H HM) he
    rw [hp,hz,zero_mul]
  have hb : WP.x L a b b=1 := div_self he
  rw [C.pairing H ho ht HM.hb,hb] at hp
  rw [leading,div_mul_eq_mul_div]
  exact (div_eq_iff hr).mpr (hp.trans (mul_comm _ _))

include H ho ht in
theorem linked_scale {m : K} {v : J → K} (f : K →+* ℂ) (hm : f m=WP.lam L a b)
    (hv : ∀ i : J, i≠0 → f (v i)=WP.x L a b (C.rep i)) (HM : Mark M a b) :
    f (leading m v) * (℘[L] b-℘[L] a) = ℘[M] b-℘[M] a := by
  rw [map_leading f hv,hm]
  exact C.first_term H ho ht HM

include H ho ht in
theorem eigenvalue {m : K} {v : J → K} (f : K →+* ℂ) (hm : f m=WP.lam L a b)
    (hv : ∀ i : J, i≠0 → f (v i)=WP.x L a b (C.rep i)) (HM : Mark M a b)
    {α : ℂ} (ha : α≠0) (hs : ∀ z : ℂ, α*z∈L.lattice ↔ z∈M.lattice)
    (h₁ : α*a-a∈L.lattice) (h₂ : α*b-b∈L.lattice) :
    f (leading m v) = α^2 ∧ push m m v = m := by
  have hs' := C.linked_scale H ho ht f hm hv HM
  rw [←WP.similarP ha hs b,←WP.similarP ha hs a,WP.eq_of_period L h₁,
    WP.eq_of_period L h₂,←mul_sub] at hs'
  refine ⟨mul_right_cancel₀ (sub_ne_zero.mpr H.hd) hs', f.injective ?_⟩
  rw [(C.linked_mark H ho ht f hm hv HM).2,hm,HM.third_value,H.third_value,
    Frame.scaled_x ha hs h₁ h₂]
  unfold WP.x
  rw [WP.eq_of_period L (show α*(a+b)-(a+b) ∈ L.lattice from by
    convert L.lattice.add_mem h₁ h₂ using 1; ring)]

end Cover
end ReciprocalSums.ComplexMultiplication.Norm

namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair
open scoped Classical

variable {ι : AA →+* ℂ} {L M : PeriodPair} {a b : ℂ}
  {J : Type*} [AddCommGroup J] {N : ℕ}

/-- A finite-index enlargement of a period lattice admits a genuine basis;
there is no assumption that the kernel was given in Smith normal form. -/
theorem between (D : Submodule ℤ ℂ) (h : L.lattice ≤ D)
    (h' : D ≤ M.lattice) : ∃ P : PeriodPair, P.lattice = D := by
  let : DiscreteTopology D := DiscreteTopology.of_subset
    (s:=(M.lattice : Set ℂ)) (t:=(D:Set ℂ)) (inferInstanceAs (DiscreteTopology M.lattice)) h'
  let : IsZLattice ℝ D := ⟨top_unique
    ((le_of_eq ((inferInstance : IsZLattice ℝ L.lattice).span_top.symm)).trans
      (Submodule.span_mono (show (L.lattice:Set ℂ) ⊆ (D:Set ℂ) from h)))⟩
  let B := Module.finBasisOfFinrankEq ℤ D
    (show Module.finrank ℤ D=2 by rw [ZLattice.rank ℝ D,Complex.finrank_real_complex])
  let R := B.ofZLatticeBasis ℝ
  have hb : ![R 0,R 1]=⇑R := by funext i; fin_cases i <;> rfl
  let P : PeriodPair := ⟨R 0,R 1,by rw [hb]; exact R.linearIndependent⟩
  have hr : P.basis=R := by
    ext1 i
    fin_cases i
    · exact P.basis_zero
    · exact P.basis_one
  exact ⟨P,by rw [P.lattice_eq_span_range_basis,hr]; exact B.ofZLatticeBasis_span ℝ⟩

/-- Lift an arbitrary embedded finite torsion kernel to a genuine period
overlattice with the prescribed representatives and the original group
law, in the same algebraic table. -/
theorem quotient (A : Frame ι L a b) (F : J →+ Points A.μ)
    (hi : Function.Injective F) (hn : 0<N) (ht : ∀ j:J, N • j=0) :
    ∃ (P : PeriodPair) (C : Cover L P J), C.kernel A.D ι A.eq hn ht = F := by
  let T := A.D.table ι A.eq
  have hw (j:J) : ∃ t : grid L, T t = F j := A.hit hn (F j)
    (by rw [←map_nsmul,ht,map_zero])
  let r (j:J) : grid L := if j=0 then 0 else (hw j).choose
  have hr (j:J) : T (r j)=F j := by
    by_cases h:j=0
    · simp [r,h]
    · simp only [r,if_neg h]; exact (hw j).choose_spec
  let D := ((F.range.comap T).map (grid L).subtype).toIntSubmodule
  have hD (z:ℂ) : z ∈ D ↔ ∃ t:grid L, T t∈F.range ∧ (t:ℂ)=z := Iff.rfl
  have h : L.lattice ≤ D := by
    intro z hz
    let v : grid L := ⟨z,1,Nat.one_pos,by rw [one_smul]; exact hz⟩
    exact (hD _).mpr ⟨v,⟨0,(map_zero _).trans ((A.D.zero ι A.eq v).mpr hz).symm⟩,rfl⟩
  have hN : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have h' : D ≤ (pull L (N:ℂ) hN).lattice := by
    intro z hz
    obtain ⟨t,⟨j,hj⟩,rfl⟩ := (hD _).mp hz
    rw [←pull_iff L hN,←nsmul_eq_mul]
    apply (A.D.order ι A.eq t N).mp
    change N • T t=0
    rw [←hj,←map_nsmul,ht,map_zero]
  obtain ⟨P,hP⟩ := between D h h'
  let C : Cover L P J := {
    rep := fun j => r j
    zero := by simp [r]
    le := by rw [hP];exact h
    mem := fun j => by rw [hP];exact (hD _).mpr ⟨r j,⟨j,(hr j).symm⟩,rfl⟩
    add := fun i j => by
      apply (A.D.residue ι A.eq (r i+r j) (r (i+j))).mp
      change T (r i+r j) = T (r (i+j))
      rw [map_add,hr,hr,hr,map_add]
    sep := fun j hj => hi <| (hr j).symm.trans (((A.D.zero ι A.eq (r j)).mpr hj).trans (map_zero _).symm)
    all := fun z hz => by
      rw [hP] at hz
      obtain ⟨t,⟨j,hj⟩,rfl⟩ := (hD _).mp hz
      exact ⟨j,(A.D.residue ι A.eq t (r j)).mp (hj.symm.trans (hr j).symm)⟩ }
  refine ⟨P,C,?_⟩
  apply AddMonoidHom.ext
  intro j
  exact hr j

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
end
