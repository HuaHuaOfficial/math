import ReciprocalSums.Descent.ComplexMultiplication.CMChart

/-! Primitive weighted *algebraic* sums of inverse j on the actual
old CM disk, and transfer of the finite difference test to any measured
row. This does not assert nonvanishing of an elliptic logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Frobenius Tate IsUltrametricDist ReciprocalSums.QuadraticOrders
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
variable {n p N q : ℕ} {F G : Disk A n → K₂} (a : ClassGroup A → ℤ_[2])

theorem grouped {c : ℝ} (hc : 0 ≤ c) (h : ∀ d, ‖F d-G d‖≤c) (t : M n) :
    ‖groupAt a F t-groupAt a G t‖ ≤ c := by
  rw [groupAt,groupAt,←Finset.sum_sub_distrib]
  apply Half.ultra _ _ hc
  intro d _
  by_cases hd : coord a d=t
  · simpa only [if_pos hd] using h d
  simp [hd,hc]

theorem stable (τ : ℕ → Disk A n ≃ Disk A n)
    (h : ∀ d, C8 (F d) (G d)) (rs : List ℕ) (ho : ∀ r∈rs, Odd r) (d : Disk A n) :
    C8 (sieve τ (eisA K₂) (eisB K₂) F rs d) (sieve τ (eisA K₂) (eisB K₂) G rs d) := by
  induction rs generalizing d with
  | nil => exact h _
  | cons r rs ih =>
    have h1 := ih (fun t ht => ho _ (List.mem_cons_of_mem _ ht))
    obtain ⟨ha,hb⟩ := odd_terms (ho r List.mem_cons_self)
    simp only [sieve,List.foldr_cons,step,pull,Function.comp_apply,C8] at h1 ⊢
    rw [show ∀ a b x y z x' y' z' : K₂,
        x-a*y+b*z-(x'-a*y'+b*z')=(x-x')-a*(y-y')+b*(z-z') by intros;ring]
    apply add_norm_le
    · apply sub_norm_le (h1 _)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha.trans (by norm_num))).trans (h1 _)
    rw [norm_mul,hb,one_mul]
    exact h1 _

theorem half_distance {U V : M (n+1) → K₂}
    (hp : ReverseSign U) (h : ∀ d, ‖U d - V d‖ ≤ 1/4) :
    Close U (oddPart V) := by
  have t : Close (oddPart U) (oddPart V) := by
    intro j
    rw [oddPart,oddPart,←sub_div,show ∀ a b c d : K₂, a-b-(c-d)=a-c-(b-d) by intros;ring,
      norm_div,two_norm]
    exact (div_le_div_of_nonneg_right (sub_norm_le (h _) (h _)) (by norm_num : (0:ℝ)≤1/2)).trans
      (by norm_num)
  rw [hp.takeOdd] at t
  exact t

def picked (σ : ℂ →+* K₂) : PairClass → K₂ := fun P => σ (ji P)

open Polynomial in
theorem char_lift {K : Type*} [Field K] [IsAlgClosed K] (ρ : K →+* K₂)
    {θ : AddChar (M n) K₂} (ht : θ.IsPrimitive) :
    ∃ ψ : AddChar (M n) K, ψ.IsPrimitive ∧ ∀ j, ρ (ψ j) = θ j := by
  have h (j : M n) : ∃ z : K, ρ z = θ j := by
    change θ j ∈ ρ.range
    have he : θ j ^ (2^n) = 1 := by
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
        ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]
    apply (IsAlgClosed.splits ((X:K[X])^(2^n)-C 1)).mem_range_of_isRoot
      (X_pow_sub_C_ne_zero (show 0<2^n by positivity) 1)
    simp [IsRoot,he]
  choose g hg using h
  let ψ : AddChar (M n) K := {
    toFun := g
    map_zero_eq_one' := by apply ρ.injective; rw [hg,map_one,AddChar.map_zero_eq_one]
    map_add_eq_mul' := by
      intro j k
      apply ρ.injective
      rw [map_mul,hg,hg,hg,AddChar.map_add_eq_mul] }
  refine ⟨ψ,AddChar.zmod_char_primitive_of_eq_one_only_at_zero _ _ ?_,hg⟩
  intro j he
  apply (AddChar.IsPrimitive.zmod_char_eq_one_iff _ ht j).mp
  change g j=1 at he
  rw [←hg,he,map_one]

variable {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ x, σ (o.i x) = incl (S.e x))
    (B : Reps A N q) (hd : 2∣N) (hm : p%8=7)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1)
include hσ hd hm hu

theorem residues (D : Fibre S.e o (n+1)) {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r)) :
    let V := groupAt a (sieve τ (eisA K₂) (eisB K₂)
      (picked σ ∘ D.genuine π B) (tame N).toList)
    let Y := groupAt a (sieve τ (eisA K₂) (eisB K₂)
      (etaSum S o B (eisLog σ)) (tame N).toList)
    Cut (oddPart V) (charge b (tame N).toList) (2^n) ∧
      Close Y (oddPart V) ∧ Close Y V := by
  intro V Y
  obtain ⟨hc,_,hp⟩ := exact_cut a S o hσ B hd hm hu n hb ht
  have h : ∀ j, ‖Y j-V j‖≤1/8 :=
    grouped a (show (0:ℝ)≤1/8 by norm_num)
      (stable τ (fun d => (crossed o S hσ hm hd D B d).2) _
        (fun _ hr => tame_odd (Finset.mem_toList.mp hr)))
  have he := half_distance hp (V:=V) (fun d => (h d).trans (by norm_num))
  exact ⟨Cut.congr he hc,he,fun j => (h j).trans (by norm_num)⟩

/-- A native comparison only on the deleted rows. If the other row is
anti-invariant, ordinary norm 1/2 (not 1/4) suffices on this row. -/
theorem enough (D : Fibre S.e o (n+1)) {b : ℕ → ℤ_[2]}
    {τ : ℕ → Disk A (n+1) ≃ Disk A (n+1)}
    (hb : ∀ r ∈ tame N, b r ≠ 0)
    (ht : ∀ r ∈ tame N, ∀ d, coord a (τ r d) = coord a d + red (n+1) (b r))
    (hk : charge b (tame N).toList < 2^n) {u v : ℕ → K₂}
    (G : Disk A (n+1) → K₂)
    (he : ∀ j, ‖sieve τ (eisA K₂) (eisB K₂) (picked σ ∘ D.genuine π B)
                      (tame N).toList j - sieve τ u v G (tame N).toList j‖≤1/2)
    (hodd : ReverseSign (groupAt a (sieve τ u v G (tame N).toList))) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧ trSum θ a G ≠ 0 := by
  apply hit a ht (exact_cut a S o hσ B hd hm hu n hb ht).1 hk (u:=u) (v:=v)
  rw [hodd.takeOdd]
  exact (residues a S o hσ B hd hm hu D hb ht).2.2.trans
    (grouped a (by norm_num : (0:ℝ)≤1/2) he)

/-- No condition on odd prime translations is needed to get the first
primitive row in the undepleted, auxiliary j table. -/
theorem ji_primitive (D : Fibre S.e o (n+1)) :
    ∃ θ : AddChar (M (n+1)) K₂, θ.IsPrimitive ∧
      trSum θ a (picked σ ∘ D.genuine π B) ≠ 0 := by
  let Y := groupAt (n:=n+1) a (etaSum S o B (eisLog σ))
  let G : Disk A (n+1) → K₂ := picked σ ∘ D.genuine π B
  have hr := raw_reverse a S o B hd hm σ n
  have hw := raw_bdd a S o hσ B hd hm (n+1)
  have he : Close Y (oddPart (groupAt a G)) :=
    half_distance hr (fun j =>
      grouped a (F:=etaSum S o B (eisLog σ)) (G:=G) (by norm_num : (0:ℝ)≤1/4)
        (fun d => le_trans (b:=(1:ℝ)/8) (crossed o S hσ hm hd D B d).2 (by norm_num)) j)
  have hc : Cut Y 0 (2^n) := cut_raw hw (hr.period hw) (by
    simpa only [running,zero_add] using Half.half_unit S o hσ B a hd hm hu n)
  have h0 : ¬Small Y := fun h => (show 0<2^n by positivity).not_ge (by simpa using (hc 0).mp h)
  obtain ⟨θ,hθ,hn⟩ := primitive_test (groupAt a G) (fun h => h0 (he.small.mpr h))
  rw [count_fibre] at hn
  exact ⟨θ,hθ,hn⟩

omit hσ in
theorem algebraic (D : Fibre S.e o (n+1)) (ι : AA →+* ℂ)
    (T : Disk A (n+1) → Velu.Tables ι N)
    (hT : ∀ j, Marked o π (descendant o S.e (B.rep j.1).val j.2 ((n+1)+2)) (T j)) :
    ∃ θ : AddChar (M (n+1)) AA, θ.IsPrimitive ∧
      trSum θ a (fun j => (jm (T j))⁻¹) ≠ 0 := by
  obtain ⟨σ,hσ⟩ := place S o
  obtain ⟨ψ,hψ,hn⟩ := ji_primitive a S o hσ B hd hm hu D
  obtain ⟨θ,hθ,he⟩ := char_lift (σ.comp ι) hψ
  refine ⟨θ,hθ,fun h => hn ?_⟩
  have eq (j : Disk A (n+1)) :
      (σ.comp ι) ((jm (T j))⁻¹) = picked σ (D.genuine π B j) := by
    have hj : (T j).point = D.genuine π B j := by
      rw [Marked.point _ o π (hT j),descendant_top o S.e _ D]
      rfl
    rw [←hj,picked,same_ji _ o S hd _ ((B.hN j.1).smaller hd) _ (hT j)]
    rfl
  simpa only [trSum,map_sum,map_mul,he,eq,map_zero,Function.comp_apply] using
    congrArg (σ.comp ι) h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
