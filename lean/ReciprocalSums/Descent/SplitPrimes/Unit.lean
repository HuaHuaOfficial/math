import ReciprocalSums.Descent.SplitPrimes.Rational

/-! RRU. No unbounded-height argument is needed for primitivity of
the translation law. A *single* algebraic inverse-j row has absolute
value square equal to 1/2 at the first nontrivial level. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return ReciprocalSums.Frobenius ReciprocalSums.Selmer IntermediateField
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
    {a:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ} {P:Reps A N q}
    {σ:ℂ→+*K₂} {g:cutGroup χ} {b:ℤ_[2]}

def jCell (ιc:AA→+*ℂ) (π:A→+*ZMod N) (D:Fibre e o n)
    (P:Reps A N q) (a:ClassGroup A→ℤ_[2]) (t:M n) : AA :=
  ∑ v, if coord a v=t then jInv ιc π D P v else 0

theorem j_move (hg:Law ιc o e π P a g b) (D:Fibre e o n) (t:M n) :
    g.val (jCell ιc π D P a t) = jCell ιc π D P a (t+red n b) := by
  obtain ⟨τ,hτ⟩ := hg n D
  unfold jCell
  rw [map_sum]
  conv_rhs => rw [←Equiv.sum_comp τ]
  refine Finset.sum_congr rfl (fun j _=>?_)
  have hl := congrFun (hτ j).2 0
  change g.val (liftJ ιc (D.genuine π P j) 0)=_ at hl
  simp only [(hτ j).1,add_left_inj,apply_ite,jInv,map_inv₀,hl,map_zero]
  split_ifs <;> rfl

theorem j_approx (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N) (ιc:AA→+*ℂ)
    (hσ:∀x,σ (o.i x)=incl (S.e x))
    (D:Fibre S.e o n) (P:Reps A N q) (a:ClassGroup A→ℤ_[2]) (t:M n) :
    ‖groupAt a (etaSum S o P (eisLog σ)) t -
       (σ.comp ιc) (jCell ιc π D P a t)‖≤1/8 := by
  have he (v:Disk A n) : (σ.comp ιc) (jInv ιc π D P v)=picked σ (D.genuine π P v) := by
    rw [RingHom.comp_apply,jInv,map_inv₀,Distinguish.coordinate S ho hd,inv_inv]
    rfl
  have h := grouped a (F:=etaSum S o P (eisLog σ)) (G:=picked σ ∘ D.genuine π P)
    (by norm_num : (0:ℝ)≤1/8) (fun d=>(crossed o S hσ ho hd D P d).2) t
  simpa only [groupAt,jCell,map_sum,apply_ite,he,map_zero,Function.comp_apply] using h

theorem j_uniform (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N) (ιc:AA→+*ℂ)
    (hσ:∀x,σ (o.i x)=incl (S.e x)) (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (D:Fibre S.e o (n+1)) (P:Reps A N q) (a:ClassGroup A→ℤ_[2]) (t:M (n+1)) :
    ‖(σ.comp ιc) (jCell ιc π D P a t)‖^(2^(n+1):ℕ)=1/2 := by
  obtain ⟨x,hx⟩ := lift_digits a t
  have he := j_approx S ho hd ιc hσ D P a t
  rw [group_opposite S o P σ a t x hx,norm_sub_rev] at he
  have h₀ := opposite_norm S o hσ P hd ho hu x n
  have hl : 1/8<‖foldRay S o P σ (n+1) x‖ := by
    by_contra! h
    have hle := pow_le_of_le_one (norm_nonneg _) (h.trans (by norm_num))
      (show (2:ℕ)^(n+1)≠0 by positivity)
    rw [h₀] at hle
    linarith
  rwa [norm_stays (he.trans_lt hl)]

theorem dyadic_gap (x:ℚ_[2]) : ‖x‖^2≠1/2 := by
  intro hx
  have h : ‖x‖<1 := by nlinarith
  let u:ℤ_[2] := ⟨x,h.le⟩
  obtain ⟨y,hy⟩ := (PadicInt.norm_lt_one_iff_dvd u).mp h
  have hu : ‖x‖≤1/2 := by
    change ‖u‖≤1/2
    rw [hy,norm_mul]
    have hn : ‖(2:ℤ_[2])‖=1/2 := by simpa using PadicInt.norm_p (p:=2)
    rw [Nat.cast_ofNat,hn]
    exact mul_le_of_le_one_right (by norm_num) y.property
  nlinarith [norm_nonneg x]

theorem law_odd (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {v:cutGroup χ→ℤ_[2]} (h:∀g,Law ιc o S.e π P a g (v g)) :
    ∃g,red 1 (v g)≠0 := by
  by_contra! hev
  obtain ⟨D⟩ := fibre_exists o S.e hd 1
  obtain ⟨σ,hσ⟩ := place S o
  have ht : jCell ιc π D P a 0 ∈ cutField χ := by
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    let γ:cutGroup χ := ⟨g,hg⟩
    have hh := j_move (h γ) D 0
    rw [hev,add_zero] at hh
    exact hh
  obtain ⟨x,hx⟩ := cut_dyadic (ρ:=σ.comp ιc) hχ hs ht
  have h₀ := j_uniform (n:=0) S ho hd ιc hσ hu D P a 0
  have he : ‖algebraMap ℚ_[2] K₂ x‖=‖x‖ := PadicComplex.norm_extends' 2 x
  rw [←hx,he] at h₀
  exact dyadic_gap x (by simpa using h₀)

theorem exponent_zero (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {v:cutGroup χ→ℤ_[2]} {d:ℕ}
    (h:∀g,Law ιc o S.e π P a g (2^d * v g)) : d=0 := by
  obtain ⟨g,hg⟩ := law_odd S ho hd hu hχ hs (v:=fun g=>2^d*v g) h
  by_contra he
  apply hg
  rw [red_zero]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ_[2]) (Nat.one_le_iff_ne_zero.mpr he)) _

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
