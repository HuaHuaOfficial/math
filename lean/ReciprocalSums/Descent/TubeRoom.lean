import ReciprocalSums.Descent.TubeLift

/-! For a genuinely odd period family already at the deleted level,
there is no need to divide by two on the geometric side, nor to test
a separated polynomial or assume an additive logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Tube
open ReciprocalSums.Selmer ReciprocalSums.Frobenius _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Tate IsUltrametricDist
open CM.QSeries CM.QSeries.Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]
variable {K : ℕ} {m ε : ℚ} {A : Type} [CommRing A] [IsDedekindDomain A] {N n:ℕ}
    [Fintype (ClassGroup A)] {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}

theorem idle (τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)) (U : Disk A (n+1) → K₂) (rs:List ℕ) :
    sieve τ (fun _ => 0) (fun _ => 0) U rs=U := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change step (τ r) 0 0 (sieve τ (fun _ => 0) (fun _ => 0) U rs)=U
    rw [ih]
    funext d
    simp [step]


/- The passage to a strict denominator bound: square the upper row,
rather than dividing a congruence by a nonunit in the residue ring. -/
namespace Room
theorem glue {w x y : K₂} (h : ‖w-x‖ ≤ 1/2) (k : ‖x-y‖ ≤ 1/2) :
    ‖w-y‖ ≤ 1/2 := by
  rw [←sub_add_sub_cancel w x y]
  exact add_norm_le h k

theorem add {x y u v : K₂} (hx:‖x‖≤1) (hy:‖y‖≤1)
    (h : ‖x^2-u‖ ≤ 1/2) (k : ‖y^2-v‖ ≤ 1/2) :
    ‖(x+y)^2-(u+v)‖ ≤ 1/2 := by
  rw [show (x+y)^2-(u+v)=(x^2-u)+(y^2-v)+2*x*y by ring]
  refine add_norm_le (add_norm_le h k) ?_
  rw [norm_mul,norm_mul,two_norm]
  exact (mul_le_of_le_one_right (by positivity) hy).trans
    (mul_le_of_le_one_right (by norm_num) hx)

theorem sq {x y : K₂} (hx:‖x‖≤1) (hy:‖y‖≤1)
    (h : ‖x-y‖≤1/2) : ‖x^2-y^2‖≤1/2 := by
  rw [sq_sub_sq,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (add_norm_le hx hy)).trans h

theorem as_add {r : ℕ} (ho : Odd r) (b j : M n) {G : M n → K₂} (hg : Bdd G) :
    ‖stepAt b r G j - (G j+G (j-b-b))‖ ≤ 1/2 := by
  have h₀ : eisB K₂ r=eisA K₂ r - 1 := by
    have hw : (r:K₂)≠0 := Nat.cast_ne_zero.mpr ho.pos.ne'
    unfold eisA eisB
    field_simp <;> ring
  rw [stepAt,h₀,show G j - eisA K₂ r*G (j-b) + (eisA K₂ r-1)*G (j-b-b) -
      (G j+G (j-b-b)) = eisA K₂ r*(G (j-b-b)-G (j-b))-2*G (j-b-b) by ring]
  apply sub_norm_le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sub_norm_le (hg _) (hg _))).trans
      (odd_terms ho).1
  rw [norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (hg _)

def below (U : M (n+1) → K₂) (V : M n → K₂) :=
  ∀ t : ℤ_[2], ‖U (red _ t)^2-V (red _ t)‖ ≤ 1/2

theorem below.step {U : M (n+1) → K₂} {V : M n → K₂} (H : below U V)
    (hu : Bdd U) (hv : Bdd V) {r : ℕ} (ho : Odd r) (b : ℤ_[2]) :
    below (stepAt (red (n+1) b) r U) (stepAt (red n b) r V) := by
  intro j
  refine glue (sq (hu.stepAt ho _ _) (add_norm_le (hu _) (hu _)) (as_add ho _ _ hu)) ?_
  apply glue _ (by rw [norm_sub_rev]; exact as_add ho _ _ hv)
  exact add (hu _) (hu _) (H j) (by simpa only [map_sub] using H (j-b-b))

variable (a : ClassGroup A → ℤ_[2])
theorem old_bound {V : M (n+1) → K₂} {U : Disk A (n+2) → K₂}
    (H : below (groupAt a U) V)
    (hu : Bdd (groupAt a U)) (hv : Bdd V) (hc : Cut V 0 (2^n))
    {b : ℕ → ℤ_[2]} {τ : ℕ → Disk A (n+2) ≃ Disk A (n+2)}
    (rs : List ℕ)
    (ht : ∀ r∈rs, Odd r ∧ b r ≠ 0 ∧
      ∀ d, coord a (τ r d) = coord a d + red (n+2) (b r)) :
    let X := groupAt a (sieve τ (eisA K₂) (eisB K₂) U rs)
    ∃ W : M (n+1) → K₂,
      Bdd X ∧ Bdd W ∧ Cut W (charge b rs) (2^n) ∧ below X W := by
  induction rs with
  | nil => exact ⟨V,hu,hv,hc,H⟩
  | cons r rs ih =>
    obtain ⟨ho,hb,hs⟩ := ht r List.mem_cons_self
    obtain ⟨W,hw,hd,hc',hh⟩ := ih (fun t h => ht _ (List.mem_cons_of_mem _ h))
    have he : groupAt a (sieve τ (eisA K₂) (eisB K₂) U (r::rs)) =
        stepAt (red (n+2) (b r)) r (groupAt a (sieve τ (eisA K₂) (eisB K₂) U rs)) :=
      group_step a hs _ r
    simp only [he,show charge b (r::rs)=2^((b r).valuation+1)+charge b rs by simp [charge]]
    exact ⟨_,hw.stepAt ho _,hd.stepAt ho _,cut_local hb ho hd hc',hh.step hw hd ho _⟩

theorem separate {V : M (n+1) → K₂} {U : Disk A (n+2) → K₂}
    (H : below (groupAt a U) V)
    (hu : Bdd (groupAt a U)) (hv : Bdd V) (hc : Cut V 0 (2^n))
    {b : ℕ → ℤ_[2]} {τ : ℕ → Disk A (n+2) ≃ Disk A (n+2)}
    (rs : List ℕ)
    (ht : ∀ r∈rs, Odd r ∧ b r ≠ 0 ∧
      ∀ d, coord a (τ r d) = coord a d + red (n+2) (b r))
    (hk : charge b rs < 2^n) :
    ∃ t, 2/3 < ‖groupAt a (sieve τ (eisA K₂) (eisB K₂) U rs) t‖ := by
  obtain ⟨W,-,-,h,h'⟩ := old_bound a H hu hv hc rs ht
  by_contra! hno
  have hs : Small W := by
    intro t
    obtain ⟨v,rfl⟩ := red_onto _ t
    rw [←sub_add_cancel (W _) ((groupAt a (sieve τ (eisA K₂) (eisB K₂) U rs) (red _ v))^2)]
    refine add_norm_le (by rw [norm_sub_rev]; exact h' v) ?_
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hno _) 2).trans (by norm_num)
  exact hk.not_ge (by simpa using (h 0).mp hs)

end Room

variable
    {p q : ℕ} {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (a : ClassGroup A → ℤ_[2]) (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)

include hσ hm
theorem rows_below (hd : 2∣N) (n : ℕ) :
    Room.below (groupAt (n:=n+1) a (etaSum S o B (eisLog σ)))
      (groupAt (n:=n) a (etaSum S o B (eisLog σ))) := by
  intro j
  obtain ⟨x,hx⟩ := lift_digits a (red (n+1) j)
  have hy (c) : red n (log4 (x c))=red n (a c) - red n j := by
    have ht : red (n+1) (log4 (x c)-(a c-j))=0 := by rw [map_sub,map_sub,hx,sub_self]
    rw [←map_sub,←sub_eq_zero,←map_sub,red_zero]
    exact dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) ((red_zero _ _).mp ht)
  rw [group_opposite S o B σ a _ _ hx,group_opposite S o B σ a _ _ hy,
    foldRay,foldRay,Finset.sum_add_distrib,Finset.sum_add_distrib]
  have h (y : ClassGroup A → ℤ_[2]ˣ) :
      ‖(∑ c,ray S o B σ (n+1) c (y c))^2 - ∑ c,ray S o B σ n c (y c)‖≤1/2 :=
    sum_square _ _ _ (fun c => ray_norm S o hσ B hd hm _ _ _) (fun c =>
      log_square S o hσ hd hm _ ((B.hN c).smaller hd) (y c).isUnit (n+1))
  exact Room.add (sum_norm_le _ _ (fun _ => ray_norm S o hσ B hd hm _ _ _))
    (sum_norm_le _ _ (fun _ => ray_norm S o hσ B hd hm _ _ _)) (h x) (h (fun c => -x c))

include hu
theorem generous {τ : ℕ → Disk A (n+2) ≃ Disk A (n+2)} (D : Fibre S.e o (n+2))
    (hd : 2∣N) {b : ℕ → ℤ_[2]} (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+2) (b r))
    (hk : charge b (tame N).toList < 2^n) :
    ∃ t, 2/3 < ‖groupAt a (sieve τ (eisA K₂) (eisB K₂)
      (Return.picked σ ∘ D.genuine π B) (tame N).toList) t‖ := by
  have hp := raw_reverse a S o B hd hm σ n
  have hf := raw_bdd a S o hσ B hd hm (n+1)
  have hh := cut_raw hf (hp.period hf) (by
    simpa only [running,zero_add] using Half.half_unit S o hσ B a hd hm hu n)
  obtain ⟨t,ht'⟩ := Room.separate a (rows_below a S o hσ B hm hd (n+1))
    (raw_bdd a S o hσ B hd hm (n+2)) hf hh (τ:=τ) (tame N).toList
    (fun r hr => ⟨tame_odd (Finset.mem_toList.mp hr),hb _ (Finset.mem_toList.mp hr),
      ht _ (Finset.mem_toList.mp hr)⟩) hk
  have hg := (Return.residues a S o hσ B hd hm hu D hb ht).2.2 t
  refine ⟨t,?_⟩
  by_contra! hno
  apply ht'.not_ge
  have h := add_norm_le (hg.trans (by norm_num : (1:ℝ)/2≤2/3)) hno
  rwa [sub_add_cancel] at h

theorem strong_witness {τ : ℕ → Disk A (n+2) ≃ Disk A (n+2)} (s : Sample K ε m) (hN : supports m N)
    (D : Fibre S.e o (n+2)) (ι₀ : AA →+* ℂ) {b : ℕ → ℤ_[2]}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+2) (b r))
    (hk : charge b (tame N).toList < 2^n)
    (Y : PairClass → Geom m) {δ : K₂} (hδ : δ ≠ 0) (hδ₁ : ‖δ‖≤1)
    (hhalf : ∀ j, Y (D.genuine π B (twin (n+1) j)) = -Y (D.genuine π B j))
    (hread : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d (tree (tame N).toList) -
      tag (σ.comp ι₀) δ (Y (D.genuine π B d))‖ ≤ 2/3) :
    ∃ t, ∀ k : ℕ, 0<k →
      k • (fibrePoint a (Y ∘ D.genuine π B) t -
        fibrePoint a (Y ∘ D.genuine π B) (t+2^(n+1))) ≠ 0 := by
  obtain ⟨G,hG⟩ := on_sample s (σ.comp ι₀) hδ hδ₁
  have hd := hN 2 Nat.prime_two (bad_even m)
  let Z := G ∘ (Y ∘ D.genuine π B)
  have hz : halfRow Z=Z := by
    funext d
    simp only [halfRow,Z,Function.comp_apply,hhalf,map_neg]
    ring
  have hi (d : Disk A (n+2)) : ‖(Return.picked σ ∘ D.genuine π B) d‖≤1 :=
    (Return.crossed o S hσ hm hd D B d).1.le
  let U := sieve τ (eisA K₂) (eisB K₂) (Return.picked σ ∘ D.genuine π B) (tame N).toList
  have he (d) : ‖U d-Z d‖≤2/3 := by
    have hi' := disk_tree τ _ hi (tame N).toList
      (fun _ h => tame_odd (Finset.mem_toList.mp h)) d
    rw [norm_sub_rev] at hi'
    have htest := sub_norm_le (disk_bdd τ _ hi d (tree (tame N).toList))
      ((hread d).trans (by norm_num : (2:ℝ)/3≤1))
    rw [sub_sub_cancel] at htest
    have hg := hG _ htest
    rw [norm_sub_rev] at hg
    have ha := add_norm_le (add_norm_le (hi'.trans (by norm_num : (1:ℝ)/2≤2/3)) (hread d))
      (hg.trans (by norm_num : (1:ℝ)/2≤2/3))
    rw [sub_add_sub_cancel,sub_add_sub_cancel] at ha
    exact ha
  obtain ⟨t,ht'⟩ := generous a S o hσ B hm hu D hd hb ht hk
  have hn : groupAt a Z t≠0 := by
    intro hzero
    have h₁ := Return.grouped a (by norm_num : (0:ℝ)≤2/3) he t
    rw [hzero,sub_zero] at h₁
    exact ht'.not_ge h₁
  refine ⟨t,?_⟩
  have hey : oddPart (groupAt a Z) = groupAt a Z := by
    rw [←half_eq,hz]
  have hdif : groupAt a Z t-groupAt a Z (t+2^(n+1))≠0 := by
    intro hd'
    have hh := congrFun hey t
    rw [oddPart,hd',zero_div] at hh
    exact hn hh.symm
  have ht₀ (u:M (n+2)) : G (fibrePoint a (Y ∘ D.genuine π B) u) = groupAt a Z u := by
    simp [fibrePoint,Z,groupAt,apply_ite G]
  intro k hk' hzero
  have h := congrArg G hzero
  rw [map_nsmul,map_sub,ht₀,ht₀,map_zero,nsmul_eq_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk'.ne') hdif h

end ReciprocalSums.EllipticCurves.Center.Receiver.Tube
