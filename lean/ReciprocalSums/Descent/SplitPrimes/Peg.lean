import ReciprocalSums.Descent.SplitPrimes.Odd

/-! Canonical odd local parameter obtained directly from the unmarked
inverse-j row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius IntermediateField IsUltrametricDist
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

open Return
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
    {a:ClassGroup A→ℤ_[2]} {ιc:AA→+*ℂ} {P:Reps A N q}
    {σ:ℂ→+*K₂} {g:cutGroup χ} {b:ℤ_[2]}


def peg (y:M (n+1)→AA) (t:M (n+1)) : AA :=
  (y t-y (t+2^n))/2

theorem peg_eq (ρ:AA→+*K₂) (y:M (n+1)→AA) :
    ρ ∘ peg y=oddPart (ρ ∘ y) := by
  funext t
  simp [peg,oddPart,map_ofNat]

theorem Moving.peg {v:cutGroup χ→M (n+1)} {y:M (n+1)→AA} (hy:Moving v y) :
    Moving v (Ray.peg y) := by
  intro g t
  rw [Ray.peg,Ray.peg,map_div₀,map_sub,map_ofNat,hy g,hy g,add_right_comm]

theorem raw_pen (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1∨x= -1)
    (hχ:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {v:cutGroup χ→ℤ_[2]} (h:∀g,Law ιc o S.e π P a g (v g))
    (hσ:∀x,σ (o.i x)=incl (S.e x)) (D:Fibre S.e o (n+1)) :
    let ρ := σ.comp ιc
    let W := groupAt (n:=n+1) a (etaSum S o P (eisLog σ))
    let x := peg (jCell ιc π D P a)
    ∃ r:ℝ, Pen ρ (fun g=>red (n+1) (v g)) x r ∧
      Cut (ρ ∘ x) 0 (2^n) ∧ Close W (ρ ∘ x) := by
  intro ρ W x
  let y := jCell ιc π D P a
  have hrev := raw_reverse a S o P hd ho σ n
  have hb := raw_bdd a S o hσ P hd ho (n+1)
  have hc : Cut W 0 (2^n) := cut_raw hb (hrev.period hb) (by
    simpa only [running,zero_add] using Half.half_unit S o hσ P a hd ho hu n)
  have he : Close W (ρ ∘ x) := by
    dsimp only [x]
    rw [peg_eq]
    exact half_distance hrev (fun t=>(j_approx S ho hd ιc hσ D P a t).trans (by norm_num))
  have hm : Moving (fun g=>red (n+1) (v g)) y := fun g t=>j_move (h g) D t
  have hpow (t:M (n+1)) : ‖ρ (x t)‖^(2^(n+1):ℕ)=1/2 := by
    have hn : ‖ρ (y t)‖^(2^(n+1):ℕ)=1/2 := j_uniform S ho hd ιc hσ hu D P a t
    have hl : 1/2 < ‖ρ (y t)‖ := by
      apply lt_of_pow_lt_pow_left₀ (2^(n+1):ℕ) (norm_nonneg _)
      rw [hn]
      simpa using pow_lt_pow_right_of_lt_one₀ (by norm_num:(0:ℝ)<1/2)
        (by norm_num) (show 1<(2:ℕ)^(n+1) by rw [pow_succ];have : 0<(2:ℕ)^n := (by positivity);omega)
    have hh : ‖ρ (x t)-ρ (y t)‖≤1/2 := by
      rw [←sub_add_sub_cancel (ρ (x t)) (W t) (ρ (y t))]
      exact (norm_add_le_max _ _).trans (max_le (he.symm t)
        ((j_approx S ho hd ιc hσ D P a t).trans (by norm_num)))
    rwa [norm_stays (hh.trans_lt hl)]
  let r := ‖ρ (x 0)‖
  have hpos : 0<r := by
    change 0<‖ρ (x 0)‖
    apply lt_of_pow_lt_pow_left₀ (2^(n+1):ℕ) (norm_nonneg _)
    rw [hpow,zero_pow (by positivity:2^(n+1)≠(0:ℕ))]
    norm_num
  have hi := hm.peg.unique hχ hs hpow
  refine ⟨r,⟨⟨hpos,hpow 0⟩,hm.peg,hi,?_,?_,fun {_} hy=>hy.chart hm.peg hi hχ hs⟩,
    Cut.congr he hc,he⟩
  · intro t
    exact pow_left_inj₀ (norm_nonneg _) hpos.le (by positivity:2^(n+1)≠(0:ℕ)) |>.mp
      ((hpow t).trans (hpow 0).symm)
  · intro t
    change ρ (peg y (t+2^n)) = -ρ (peg y t)
    rw [peg,peg,add_assoc,twoHalf,add_zero,←map_neg]
    congr 1
    ring


theorem Pen.copied {v:cutGroup χ→M (n+1)} {ρ:AA→+*K₂}
    {x:M (n+1)→AA} {r:ℝ} {c:ℕ}
    {Y Z:M (n+1)→K₂} (d:Pen ρ v x r) (h:Cut (ρ ∘ x) 0 (2^n))
    (hy:Row ρ v Y) (hz:Row ρ v Z) (ha:ReverseSign Y) (hb:ReverseSign Z)
    (hc:2*c<2^n) (hY:Bdd Y) (hk:Cut Y c (2^n))
    (he:∀t, ‖Y t-Z t‖≤2/3) : Cut Z c (2^n) := by
  have h₁ := d.exact_value h hy ha hY (by omega) hk
  have h₂ (t:M (n+1)) : ‖Z t‖=r^(1+2*c) := by
    have hl : (2:ℝ)/3<r^(1+2*c) := by
      apply lt_of_pow_lt_pow_left₀ 2 (pow_nonneg d.pos.le _)
      rw [←pow_mul]
      exact (show ((2:ℝ)/3)^2<1/2 by norm_num).trans_le
        (by rw [←d.pow]; exact pow_le_pow_of_le_one d.pos.le d.toScale.lt.le (by rw [pow_succ];omega))
    have ht := he t
    rw [norm_sub_rev] at ht
    exact (norm_stays (ht.trans_lt (hl.trans_eq (h₁ t).symm))).trans (h₁ t)
  intro i
  constructor
  · intro hs
    by_contra! hlt
    let k:=2^n-1-c
    have h₃ : Close (iterGap k Y) (iterGap k Z) := by
      intro t
      have hu := d.advance (hy.sub hz) k t
      rw [Row.dsub] at hu
      refine hu.trans ?_
      have h₄ := d.close hy hz ha hb (i:=1+2*c) (by rw [pow_succ];omega)
        ⟨c,by omega⟩ h₁ h₂ t
      refine (mul_le_mul_of_nonneg_right h₄ (pow_nonneg d.pos.le _)).trans ?_
      rw [←pow_add,←d.pow]
      exact pow_le_pow_of_le_one d.pos.le d.toScale.lt.le (by rw [pow_succ]; dsimp [k];omega)
    have ht := (hk k).1 (h₃.small.mpr (hs.up (by dsimp [k];omega)))
    dsimp [k] at ht
    omega
  intro hi t
  refine (d.advance hz i t).trans ?_
  rw [h₂,←pow_add,←d.pow]
  exact pow_le_pow_of_le_one d.pos.le d.toScale.lt.le (by rw [pow_succ];omega)

theorem Moving.passed {v:cutGroup χ→M (n+1)} {ρ:AA→+*K₂}
    {x:M (n+1)→AA} {b:ℕ→ℤ_[2]}
    {τ:ℕ→Disk A (n+1)≃Disk A (n+1)}
    {G:Disk A (n+1)→K₂} (hx:Moving v x) (he:ρ ∘ x=groupAt a G)
    (rs:List ℕ)
    (hs:∀r∈rs,∀j,coord a (τ r j)=coord a j+red (n+1) (b r)) :
    ∃ y:M (n+1)→AA,Moving v y ∧ ρ ∘ y=
      groupAt a (sieve τ (eisA K₂) (eisB K₂) G rs) := by
  induction rs with
  | nil => exact ⟨x,hx,he⟩
  | cons r rs ih =>
    obtain ⟨y,hy,hy'⟩ := ih (fun s h=>hs _ (List.mem_cons_of_mem _ h))
    let B := red (n+1) (b r)
    refine ⟨fun t=>y t-eisA AA r*y (t-B)+eisB AA r*y (t-B-B),?_,?_⟩
    · intro g t
      simp only [map_add,map_mul,map_sub,hy g,eisA,eisB,map_div₀,
        map_natCast,map_one,show ∀t:M (n+1),t-B+v g=t+v g-B from fun t=>by abel]
    · have hstep : groupAt a (sieve τ (eisA K₂) (eisB K₂) G (r::rs)) =
          stepAt B r (groupAt a (sieve τ (eisA K₂) (eisB K₂) G rs)) :=
        group_step a (hs r List.mem_cons_self) _ r
      rw [hstep,←hy']
      funext t
      simp only [stepAt,eisA,eisB,Function.comp_apply,map_add,map_mul,map_sub,map_div₀,
        map_natCast,map_one]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
