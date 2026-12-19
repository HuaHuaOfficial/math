import ReciprocalSums.Descent.Norms.Branch
import ReciprocalSums.Descent.ComplexMultiplication.CMPrimitive
import ReciprocalSums.CMForms.CMOrder

/-! Eliminating the disk conditions from the true group comparison:
the very same auxiliary companion, level and embedding are used
throughout. No root-number or rank conclusion is inserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open ReciprocalSums.ModularForms.Cusp AxisPair Tate Velu UpperHalfPlane Filter Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders NumberField
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors TensorProduct MatrixGroups

variable {m ε δ:ℚ} {p N q K T:ℕ} {L:PeriodPair} {α β:ℂ} {M:Model}
    (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)

-- This is the original two-coordinate germ, before recognition as a
-- global Γ₀ chart. Preserve it, not merely its projective consequence.
theorem match_period (he:WP.lam L α β=(m:ℂ)) (hN:1<N) (hd:δ≠0)
    (hp:Modular (m:=m) E N 0 δ) :
    ∃ M:Model, Match E M m δ N := by
  have h : Periods N L (fun z => arg m N 0 ((δ:ℂ)/E.r) ↑z) := hp
  have hb := allow_zero N
  have tx : finite_cusps (fun z => WP.x L α β (arg m N 0 ((δ:ℂ)/E.r) z)) := by
    refine finite_outer (U:=WP.x L α β) hN hb h ?_
    intro t
    exact ((L.meromorphic_weierstrassP t).sub (.const _ _)).div (.const _ _)
  have ty : finite_cusps (fun z => E.y (arg m N 0 ((δ:ℂ)/E.r) z)) := by
    refine finite_outer (U:=E.y) hN hb h ?_
    intro t
    exact ((L.meromorphic_derivWeierstrassP t).div (.const _ _)).div (.const _ _)
  obtain ⟨M₀,hM⟩ := model_germ hN _ _ (x_mero m hb ((δ:ℂ)/E.r) L α β)
    (fun γ hγ z => (period_coordinates E (hp γ hγ z)).1) tx (x_at_infty E he hb hd)
    (y_mero m hb ((δ:ℂ)/E.r) E)
    (fun γ hγ z => (period_coordinates E (hp γ hγ z)).2) ty (y_at_infty E he hb hd)
  exact ⟨M₀,hM⟩

theorem normalize (hd:δ≠0) (hp:Modular (m:=m) E N 0 δ) :
    ∃ δ':ℚ, δ'≠0 ∧ ‖(δ':ℚ_[2])‖≤1 ∧ Modular (m:=m) E N 0 δ' := by
  refine ⟨(δ.num:ℚ),Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hd),?_,?_⟩
  · rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  intro γ hγ z
  have h₀ : (δ.num:ℚ)=δ.den*δ := by
    have he := (div_eq_iff (show (δ.den:ℚ)≠0 from Nat.cast_ne_zero.mpr δ.den_nz)).mp δ.num_div_den
    exact he.trans (mul_comm _ _)
  have h : ∀ w:ℍ, arg m N 0 (((δ.num:ℚ):ℂ)/E.r) ↑w =
      δ.den • arg m N 0 ((δ:ℂ)/E.r) ↑w := by
    intro w
    rw [h₀,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
    unfold arg
    ring
  rw [h (γ•z),h z,←smul_sub]
  exact L.lattice.toAddSubgroup.nsmul_mem (hp γ hγ z) δ.den

variable {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]

def Survives (m:ℚ) (M:Model) (X:WithEis W p N q) : Prop :=
    ∃ a:ClassGroup (𝓞 W) → ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
      ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+2),
      ∀(ιc:AA→+*ℂ)(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+2))) F),
        θ.IsPrimitive → ∑ v, θ (coord a v) ⊗ₜ[ℤ] read ιc M m (D.genuine X.πN X.R v)≠0

theorem true_orbit [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    [NeZero N] (X:WithEis W p N q)
    (hp:p%8=7) (hu:∀x:𝓞 W,IsUnit x→x=1∨x= -1)
    (hN:1<N) (support:supports m N) (s:Sample K ε m)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) (hc:(tame N).toList.prod^2 ∣ N) : Survives m M X := by
  obtain ⟨b,hb⟩ := X.marked hu
  obtain ⟨a,ha,hsh⟩ := X.shifts hb hu
  have hf : Fans X.πN := by
    intro r hr
    obtain ⟨h,P,hP,_⟩ := hb r hr
    exact ⟨h,P,hP⟩
  obtain ⟨k,hk⟩ := primitive_group (q:=q) E hN support s he hd hδ h X.S X.o hp hf hu hc
  let b' : ℕ→ℤ_[2] := fun r => -b r
  have hb' : ∀r∈tame N, b' r≠0 := by
    intro r hr
    obtain ⟨_,_,_,_,_,hne⟩ := hb r hr
    exact neg_ne_zero.mpr hne
  refine ⟨a,ha,max k (charge b' (tame N).toList),?_⟩
  intro n hn
  obtain ⟨D,σ,τ,hact⟩ := hsh (n+2)
  let ψ := fun r => (σ r).symm
  have hψ : Acts D X.πN X.R ψ := by
    intro r hr
    obtain ⟨h,P,hP,hd',_⟩ := hact r hr
    refine ⟨b r,?_⟩
    rw [twig,dite_eq_left h,show Head.part X.πN h=P.l from hP.symm]
    exact hd'
  have ht : ∀r∈tame N, ∀d, coord a (ψ r d)=coord a d + red (n+2) (b' r) := by
    intro r hr d
    obtain ⟨_,_,_,_,_,hv,_⟩ := hact r hr
    have h := hv (ψ r d)
    rw [show σ r (ψ r d)=d by simp [ψ]] at h
    rw [show b' r= -b r from rfl,map_neg,← sub_eq_add_neg]
    exact (eq_sub_iff_add_eq).mpr h.symm
  have hcharge := ((le_max_right k (charge b' (tame N).toList)).trans hn).trans_lt n.lt_two_pow_self
  exact ⟨D,fun ιc => hk n ((le_max_left _ _).trans hn) D X.R ιc ψ hψ a b' hb' ht hcharge⟩

variable [NeZero N]
theorem sample_orbit (T:ℕ) (hN:1<N) (support:supports m N) (s:Sample K ε m)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0)
    (hp:Modular (m:=m) E N 0 δ)
    (hc:(tame N).toList.prod^2 ∣ N) (hq:q≠2) (hn:q.Coprime N) :
    ∃ (δ':ℚ) (M:Model), δ'≠0 ∧ ‖(δ':ℚ_[2])‖≤1 ∧ Match E M m δ' N ∧
      ∃ (r:ℕ) (_:Fact r.Prime) (χ:Quad ℚ)
        (c:CompanionData (T+q+4*N) m r χ),
        letI := cut_number_field c.2.2.2.2.1
        ∃ X:WithEis (cutField χ) r N q, Survives m M X := by
  obtain ⟨δ',hδ',hu',hP⟩ := normalize E hd hp
  obtain ⟨M,hM⟩ := match_period E he hN hδ' hP
  obtain ⟨r,hr,χ,c,hx⟩ := sample_eis s T (by omega : 0<N)
    (support 2 Nat.prime_two (bad_even m)) hq hn
  let := cut_number_field c.2.2.2.2.1
  let := quadratic_order (cut_degree c.2.2.2.2.1)
  obtain ⟨X⟩ := hx
  have hm : r%8=7 := by have := c.2.1; omega
  have hu := (cut_arithmetic hr.out (by have := c.2.1; omega) c.2.2.2.2.1).2
  exact ⟨δ',M,hδ',hu',hM,r,hr,χ,c,X,true_orbit E X hm hu hN support s he hδ' hu' hM hc⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
