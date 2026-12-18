import ReceiverNormFrob
import DotsCMDyadic

/-! CP364. The two branches of the actual ordinary two-adic CM tower
give a strict contraction towards the old end, with a uniform modulus.
No nonvanishing/separation of the reduced j-values is postulated. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Drift
open Tate IsUltrametricDist Return
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {v w : K₂}

theorem new_norm (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ‖v/(1+256*v)^3-w/(1+256*w)^3‖ = ‖v-w‖ := by
  have ht : ‖(256:K₂)‖ = 1/256 := by
    rw [show (256:K₂)=2^8 by norm_num,norm_pow,two_norm]; norm_num
  have hd {x:K₂} (h:‖x‖=1) : ‖(1+256*x)^3‖=1 := by
    rw [norm_pow,one_plus (x:=256*x) (by rw [norm_mul,ht,h]; norm_num),one_pow]
  have hn {x:K₂} (h:‖x‖=1) : (1+256*x)^3≠0 := by
    intro hu; have hw₀ := hd h;rw [hu,norm_zero] at hw₀; exact zero_ne_one hw₀
  have he : (v*(1+256*w)^3-(1+256*v)^3*w) = (v-w) *
      (1+ (-(3 * (256:K₂)^2 * v*w) - 256^3 * v*w*(v+w))) := by ring
  have h₁ : ‖v+w‖ ≤ 1 := add_norm_le hv.le hw.le
  have h₂ : ‖-(3 * (256:K₂)^2 * v*w) - 256^3 * v*w*(v+w)‖ ≤ 1/2 := by
    refine sub_norm_le ?_ ?_
    · rw [norm_neg,norm_mul,norm_mul,norm_mul,norm_pow,ht,hv,hw,mul_one,mul_one]
      have h : ‖(3:K₂)‖ ≤ 1 := norm_natCast_le_one K₂ 3
      linarith
    · rw [norm_mul,norm_mul,norm_mul,norm_pow,ht,hv,hw,mul_one,mul_one]
      linarith
  rw [div_sub_div _ _ (hn hv) (hn hw),he,norm_div,norm_mul,
      one_plus (h₂.trans_lt (by norm_num)),norm_mul,hd hv,hd hw]
  ring

theorem old_norm (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ‖v^2/(1+16*v)^3-w^2/(1+16*w)^3‖ ≤ ‖v-w‖ * max ‖v-w‖ (1/2) := by
  have ht : ‖(16:K₂)‖ = 1/16 := by
    rw [show (16:K₂)=2^4 by norm_num,norm_pow,two_norm]; norm_num
  have hd {x:K₂} (h:‖x‖=1) : ‖(1+16*x)^3‖=1 := by
    rw [norm_pow,one_plus (x:=16*x) (by rw [norm_mul,ht,h]; norm_num),one_pow]
  have hn {x:K₂} (h:‖x‖=1) : (1+16*x)^3≠0 := by
    intro hu; have hw₀ := hd h;rw [hu,norm_zero] at hw₀; exact zero_ne_one hw₀
  have he : (v^2*(1+16*w)^3-(1+16*v)^3*w^2) = (v-w) *
      (v-w + 2*w + 3*16*v*w - 16^3*v^2*w^2) := by ring
  rw [div_sub_div _ _ (hn hv) (hn hw),he,norm_div,norm_mul,norm_mul,
      hd hv,hd hw,one_mul,div_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine sub_norm_le (add_norm_le (add_norm_le (le_max_left _ _) ?_) ?_) ?_
  · rw [norm_mul,two_norm,hw,mul_one]; exact le_max_right _ _
  · rw [norm_mul,norm_mul,norm_mul,hv,hw,ht,mul_one,mul_one]
    have h : ‖(3:K₂)‖ ≤ 1 := norm_natCast_le_one K₂ 3
    exact le_trans (by linarith : ‖(3:K₂)‖*(1/16) ≤ 1/2) (le_max_right _ _)
  · rw [norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,hv,hw,ht]
    exact le_trans (by norm_num : (1 / 16 : ℝ)^3*1^2*1^2≤1/2) (le_max_right _ _)

theorem backward {x y : K₂} (hx : ‖x/4096‖=1) (hy : ‖y/4096‖=1) :
    let d := ‖((x+16)^3/x)⁻¹ - ((y+16)^3/y)⁻¹‖
    ‖((x+256)^3/x^2)⁻¹ - ((y+256)^3/y^2)⁻¹‖ ≤ d * max d (1/2) := by
  have a (t : K₂) : ((t+16)^3/t)⁻¹ = (t/4096)/(1+256*(t/4096))^3 := by
    rw [inv_div,show (t+16)^3=(4096:K₂)*(1+256*(t/4096))^3 by ring,
        div_mul_eq_div_div]
  have b (t : K₂) : ((t+256)^3/t^2)⁻¹ = (t/4096)^2/(1+16*(t/4096))^3 := by
    rw [inv_div,show (t+256)^3=(4096:K₂)^2*(1+16*(t/4096))^3 by ring,
        div_mul_eq_div_div,div_pow]
  dsimp
  rw [b,b,a,a,new_norm hx hy]
  exact old_norm hx hy

theorem iterate {d : ℕ → ℝ} (h : ∀ i, 0 ≤ d i)
    (hd : ∀ i, d i ≤ d (i+1) * max (d (i+1)) (1/2))
    {c:ℝ} (hc:c<1) (n l:ℕ) (h₀ : d (n+l) ≤ c) :
    d n ≤ c * max c (1/2) ^ l := by
  induction l generalizing n with
  | zero => simpa using h₀
  | succ l ih =>
    rw [show n+l.succ=n+1+l by omega] at h₀
    have hb := ih (n+1) h₀
    have hu := hb.trans (mul_le_of_le_one_right ((h _).trans h₀)
      (pow_le_one₀ (le_max_of_le_right (by norm_num)) (max_le hc.le (by norm_num))))
    rw [pow_succ,←mul_assoc]
    exact (hd n).trans (mul_le_mul hb (max_le_max_right _ hu)
      (le_max_of_le_right (by norm_num)) ((h _).trans hb))

open Filter

/-- Escape of each fixed forward difference, uniformly in the labels.
The finite levels may meet each other; only eventual avoidance of
each fixed finite list is used. -/
theorem separate {ι : Type} (s : ι → ℕ → K₂)
    (hf : ∀ n, ∃ B:Finset K₂, ∀ i, s i n ∈ B)
    (he : ∀ B:Finset K₂, ∃ n:ℕ, ∀ i, s i n ∉ B)
    (hd : ∀ i j k, ‖s i j - s i k‖ ≤
      ‖s i (j+1) - s i (k+1)‖ * max ‖s i (j+1) - s i (k+1)‖ (1/2))
    {r : ℕ} (hr:0<r) {c : ℝ} (hc:c<1) :
    ∀ᶠ k in atTop, ∀ i, c < ‖s i (k+r) - s i k‖ := by
  choose B hB using hf
  obtain ⟨m,hm⟩ := he ((Finset.range r).biUnion B)
  have gap (i:ι) : s i (m+r) ≠ s i m := by
    intro h
    have h' : ∀ k ≤ m, s i (k+r) = s i k := by
      intro k hk
      induction hk using Nat.decreasingInduction with
      | self => exact h
      | of_succ k _ ih =>
        have hu := hd i (k+r) k
        rw [show k+r+1=k+1+r by omega,ih,sub_self,norm_zero,zero_mul] at hu
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))
    have hb : ∀ t ≤ m, s i t ∈ (Finset.range r).biUnion B := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        by_cases htr:t<r
        · exact Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr htr,hB t i⟩
        have h₀ := h' (t-r) (by omega)
        rw [Nat.sub_add_cancel (by omega : r≤t)] at h₀
        rw [h₀]
        exact ih _ (by omega) (by omega)
    exact hm i (hb m le_rfl)
  let a : ℝ := max c (1/2)
  have ha : Tendsto (fun t:ℕ=>a^t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one
      (le_max_of_le_right (by norm_num)) (max_lt hc (by norm_num))
  have hb : ∀ᶠ t:ℕ in atTop, ∀ x ∈ B (m+r), ∀ y ∈ B m, x≠y → a^t < ‖x-y‖ := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    by_cases h:x=y
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    filter_upwards [ha.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr h)))]
      with t ht using fun _ => ht
  obtain ⟨l,hl⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop (m+l)] with k hk i
  by_contra! h
  let d (j:ℕ) := ‖s i (j+r) - s i j‖
  have hstep (j:ℕ) : d j ≤ d (j+1) * max (d (j+1)) (1/2) := by
    unfold d
    rw [show j+1+r=j+r+1 by omega]
    exact hd i (j+r) j
  have hdp : d (m+(k-m)) ≤ c := by rw [Nat.add_sub_of_le (by omega : m≤k)];exact h
  have hfail := iterate (d:=d) (fun _ => norm_nonneg _) hstep hc m (k-m) hdp
  have hlim := hl (k-m) (by omega) _ (hB (m+r) i) _ (hB m i) (gap i)
  exact (not_le.mpr hlim) (hfail.trans (mul_le_of_le_one_left
    (pow_nonneg (le_max_of_le_right (by norm_num)) _) hc.le))

#print axioms new_norm
#print axioms old_norm
#print axioms backward
#print axioms iterate
#print axioms separate

end DotsCurve.Center.Receiver.CM.AxisPair.Drift
end


/-! CP365. All old labels, not a generic family or a statistical
subset: conductor escape and strict contraction separate any two
levels at a fixed gap by a norm tending to one. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Drift
open Tate Return UpperHalfPlane Filter DotsMod
open AstraQuadraticOrder
open scoped MatrixGroups Manifold Topology Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
local notation "K₂" => ℂ_[2]

variable {A : Type} [CommRing A] {p N q n : ℕ} {f : Form p N}
    [IsDedekindDomain A] [Fintype (ClassGroup A)]
    (o : Oriented A f) {π : A →+* ZMod N} [NeZero N]
    (S:DyadicAt p π)

abbrev Label (A:Type) [CommRing A] := {I:Ideal A // Clean I 2} × ℤ_[2]ˣ

def raw (t : Label A) (n:ℕ) : ℂ := cusp (Lat o S.e t.1.val t.2 (n+2))

def point (σ:ℂ →+* K₂) (t:Label A) (n:ℕ) := σ (raw o S t n)

theorem normal (R : Reps A N q) (hd:2∣N) (D : Fibre S.e o n) (t:Label A) :
    ∃ j : Disk A n, raw o S t n = ji (D.genuine π R j) := by
  let I := t.1.val
  have hi : Clean I 2 := t.1.property
  let I₀ : (Ideal A)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero (by
    obtain ⟨x,hx,h₁⟩ := hi.residue (Head.part π hd)
    intro he
    rw [he] at hx
    have hx' : x=0 := hx
    rw [hx',map_zero] at h₁
    exact zero_ne_one h₁)⟩
  let c := ClassGroup.mk0 I₀
  obtain ⟨k,hk⟩ := normalize_all D π (I:=I₀) (J:=R.rep c) hi
    ((R.hN c).smaller hd) (R.at_class c).symm
  let u := redU (n+2) t.2
  have hw := hk 1 u
  rw [one_mul,one_mul] at hw
  refine ⟨(c,k*u),?_⟩
  change raw o S t n = ji (_root_.DotsCurve.Center.Receiver.CM.point π o
    (D.orbit (R.rep c).val (k*u)))
  rw [←D.clean_eq π (R.hN c),←hw]
  exact congrArg (fun T : AddSubgroup A => cusp (T.map o.i.toAddMonoidHom))
    (linked o S.e D I t.2)

theorem level_finite (R : Reps A N q) (hd : 2∣N) (σ:ℂ →+* K₂) (n:ℕ) :
    ∃ B : Finset K₂, ∀ t:Label A, point o S σ t n ∈ B := by
  obtain ⟨D⟩ := fibre_exists o S.e hd n
  refine ⟨Finset.univ.image (fun j:Disk A n => σ (ji (D.genuine π R j))),fun t=>?_⟩
  obtain ⟨j,hj⟩ := normal o S R hd D t
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg σ hj.symm⟩

theorem discard (v:ℂ) : ∃ B:Finset ℍ,
    ∀ z:ℍ, Landing.jj z=v → ∃ γ:SL(2,ℤ), γ • z∈B := by
  let P : Polynomial ℂ := Polynomial.X - Polynomial.C v
  have hp : P≠0 := Polynomial.X_sub_C_ne_zero v
  have h₀ : ∃ z:ℍ, P.eval (jv z)≠0 := (jv_nonzero hp).exists
  have hf : MDiff (fun z:ℍ => P.eval (jv z)) := fun z => mdifferentiableAt_iff.mpr
    (AnalyticAt.differentiableAt ((a_of_diff jv_holo z).poly P))
  have hr (γ:SL(2,ℤ)) : Regular (fun z:ℍ => P.eval (jv (γ•z))) := by
    simp_rw [jv_fixed γ]
    exact regular_jv.poly P
  obtain ⟨B,hB⟩ := finitely_many (N:=2) (f:=fun z:ℍ=>P.eval (jv z))
    (by decide) (fun γ _ z=>by rw [jv_fixed γ z]) hr hf h₀
  refine ⟨B,fun z hz=>hB z ?_⟩
  change jv z=v at hz
  simp [P,hz]

variable [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
   [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem avoid_one (R : Reps A N q) (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    (v : ℂ) :
    ∀ᶠ n in atTop, ∀ t:Label A, raw o S t n ≠ v := by
  obtain ⟨B,hB⟩ := discard v⁻¹
  obtain ⟨b,hb⟩ := avoids o B
  filter_upwards [eventually_ge_atTop (b+1)] with n hn t ht
  obtain _|n := n
  · omega
  obtain ⟨D⟩ := fibre_exists o S.e hd (n+1)
  obtain ⟨j,hj⟩ := normal o S R hd D t
  obtain ⟨y,w,hf⟩ := fits D (J:=R.rep j.1) hm hd (R.hN _) hfans j.2
  let z : ℍ := ⟨_,upper hf.pos⟩
  have hZ : o.i y=o.i (2*w)*(z:ℂ) := (mul_div_cancel₀ _ (det_ne hf.pos)).symm
  have hz := hf.H.shape (det_ne hf.pos) hZ
  have h₀ : Landing.jj z=v⁻¹ := by
    rw [←hz.j,←ht,hj]
    rfl
  obtain ⟨γ,hγ⟩ := hB z h₀
  exact hb (by omega : b ≤ n+1) ((R.hN j.1).smaller hd) hz γ hγ

theorem escape (R : Reps A N q) (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    (σ:ℂ →+* K₂) (B:Finset K₂) :
    ∃ n, ∀ t:Label A, point o S σ t n ∉ B := by
  have h : ∀ᶠ n in atTop, ∀ x∈B, ∀ t:Label A, point o S σ t n ≠ x := by
    rw [eventually_all_finset]
    intro x _
    by_cases hex:∃ v:ℂ, σ v=x
    · obtain ⟨v,rfl⟩ := hex
      filter_upwards [avoid_one o S R hm hd hfans v] with n hn t ht
      exact hn t (σ.injective ht)
    · exact Eventually.of_forall fun n t ht => hex ⟨raw o S t n,ht⟩
  obtain ⟨n,hn⟩ := h.exists
  exact ⟨n,fun t ht=>hn _ ht t rfl⟩

variable {σ:ℂ →+* K₂} (hσ : ∀ a, σ (o.i a)=incl (S.e a))
include hσ

theorem point_norm (hm:p%8=7) (hd : 2∣N) (t:Label A) (n:ℕ) :
    ‖point o S σ t n‖=1 := by
  obtain ⟨x,hx,_,h₀⟩ := down_pair o S hσ hm hd _ t.1.property t.2 n
  unfold point raw
  rw [h₀,norm_inv,(unit_formula hx).1,inv_one]

theorem drift (R : Reps A N q) (hm:p%8=7) (hd : 2∣N) (hfans:Fans π)
    {r:ℕ} (hr:0<r) {c:ℝ} (hc:c<1) :
    ∀ᶠ n in atTop, ∀ t:Label A, c < ‖point o S σ t (n+r)-point o S σ t n‖ := by
  refine separate _ (level_finite o S R hd σ) (escape o S R hm hd hfans σ) ?_ hr hc
  intro t i j
  obtain ⟨x,hx,h₀,h₁⟩ := down_pair o S hσ hm hd _ t.1.property t.2 (i+1)
  obtain ⟨y,hy,h₂,h₃⟩ := down_pair o S hσ hm hd _ t.1.property t.2 (j+1)
  unfold point raw
  rw [h₀,h₁,h₂,h₃]
  exact backward hx hy

#print axioms normal
#print axioms discard
#print axioms avoid_one
#print axioms drift

end DotsCurve.Center.Receiver.CM.AxisPair.Drift
end
