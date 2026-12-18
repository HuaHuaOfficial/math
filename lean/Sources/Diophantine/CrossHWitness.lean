import DotsCrossHTag
import DotsCMClasswise

/-! The oriented dyadic selector is applied to the true group of
points of E(α,β). No extra point or nonzero hypothesis is inserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic CM.QSeries CM.QSeries.Jet IsUltrametricDist
open CM.AxisPair (selector_at rat_nonzero)
open G5.AstraFrob (AA)
open scoped Classical TensorProduct nonZeroDivisors
local notation "K₂" => ℂ_[2]

section
variable {F G:Type} [Field F] [CharZero F] [AddCommGroup G] {n:ℕ}
    {θ:AddChar (ZMod (2^(n+1))) F}

def rowAt {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    (a:ClassGroup A→ℤ_[2]) (Y:CM.Disk A n→G) (t:M n) : G :=
  ∑ d, if coord a d=t then Y d else 0

theorem of_row {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    (h:θ.IsPrimitive) (a:ClassGroup A → ℤ_[2]) (Y : CM.Disk A (n+1) → G)
    (hs : ∃ t, ∀ k : ℕ, 0<k →
      k • (rowAt a Y t - rowAt a Y (t+2^n)) ≠ 0) :
    ∑ v, θ (coord a v) ⊗ₜ[ℤ] Y v ≠ 0 := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨L,hL⟩ := selector_at h
  let R : F →ₗ[ℤ] ℚ := (L.comp (LinearMap.mul ℚ F (θ (-t)))).restrictScalars ℤ
  let P : F ⊗[ℤ] G →ₗ[ℤ] ℚ ⊗[ℤ] G :=
    TensorProduct.map R (LinearMap.id : G →ₗ[ℤ] G)
  have hp (v:CM.Disk A (n+1)) :
      P ((θ (coord a v)) ⊗ₜ[ℤ] Y v) =
        (1:ℚ) ⊗ₜ[ℤ] ((if coord a v=t then Y v else 0)-
            (if coord a v=t+2^n then Y v else 0)) := by
    change (L (θ (-t)*θ (coord a v))) ⊗ₜ[ℤ] Y v = _
    have h₀ : -t+coord a v=0 ↔ coord a v=t := by
      rw [add_comm (-t) (coord a v),←sub_eq_add_neg,sub_eq_zero]
    have h₁ : -t+coord a v=2^n ↔ coord a v=t+2^n := by
      rw [add_comm (-t) (coord a v),←sub_eq_add_neg,sub_eq_iff_eq_add,add_comm (2^n) t]
    rw [←AddChar.map_add_eq_mul,hL,if_congr h₀ rfl rfl,if_congr h₁ rfl rfl,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    split_ifs <;> simp
  have he : ¬ IsOfFinAddOrder (rowAt a Y t -
        rowAt a Y (t+2^n)) := by
    intro hf
    obtain ⟨k,hk,h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hf
    exact ht k hk h0
  intro h0
  have hx := congrArg P h0
  rw [map_zero,map_sum] at hx
  simp_rw [hp] at hx
  rw [←TensorProduct.tmul_sum, Finset.sum_sub_distrib] at hx
  exact rat_nonzero he hx
end

variable {α β:ℚ} {A:Type} [CommRing A] [IsDedekindDomain A] {N n:ℕ}
    [Fintype (ClassGroup A)]
    {p q : ℕ} {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (a : ClassGroup A → ℤ_[2]) (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)

include hσ hm hu in
theorem strong_witness {τ:ℕ → CM.Disk A (n+2) ≃ CM.Disk A (n+2)}
    (hα:α≠0) (hα':‖(α:ℚ_[2])‖≤1) (htwo:‖1-((β/α:ℚ):ℚ_[2])‖≤1/4) (hd:2∣N)
    (D : Fibre S.e o (n+2)) (ι₀ : AA →+* ℂ) {b : ℕ → ℤ_[2]}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+2) (b r))
    (hk : charge b (tame N).toList < 2^n)
    (Y : PairClass → Geom α β) {δ : K₂} (hδ : δ ≠ 0) (hδ₁ : ‖δ‖≤1)
    (hhalf : ∀ j, Y (D.genuine π B (twin (n+1) j)) = -Y (D.genuine π B j))
    (hread : ∀ d, ‖onDisk τ (Return.picked σ ∘ D.genuine π B) d (tree (tame N).toList) -
      Triad.tag (σ.comp ι₀) δ (Y (D.genuine π B d))‖ ≤ 2/3) :
    ∃ t, ∀ k : ℕ, 0<k →
      k • (rowAt a (Y ∘ D.genuine π B) t -
        rowAt a (Y ∘ D.genuine π B) (t+2^(n+1))) ≠ 0 := by
  obtain ⟨G,hG⟩ := Triad.on_sample hα hα' htwo (σ.comp ι₀) hδ hδ₁
  let Z := G ∘ (Y ∘ D.genuine π B)
  have hz : halfRow Z=Z := by
    funext d
    simp only [halfRow,Z,Function.comp_apply,hhalf,map_neg]
    ring
  have hi (d : CM.Disk A (n+2)) : ‖(Return.picked σ ∘ D.genuine π B) d‖≤1 :=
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
  obtain ⟨t,ht'⟩ := Tube.generous a S o hσ B hm hu D hd hb ht hk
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
  have ht₀ (u:M (n+2)) : G (rowAt a (Y ∘ D.genuine π B) u) = groupAt a Z u := by
    simp [rowAt,Z,groupAt,apply_ite G]
  intro k hk' hzero
  have h := congrArg G hzero
  rw [map_nsmul,map_sub,ht₀,ht₀,map_zero,nsmul_eq_mul] at h
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk'.ne') hdif h

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.of_row
#print axioms DotsLift.CrossPrime.Triad.strong_witness
