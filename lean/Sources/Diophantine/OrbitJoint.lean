import DotsOrbitTips

/-! Simultaneous real and two-adic limits, keeping the two homogeneous
representatives separate. The real scale is never cast to the local field. -/
namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

def PairPoint (R : Tri ℝ) (W : Tri K) : Prop :=
  ∃ x : Tri ℚ, ∃ u : ℝ, u ≠ 0 ∧ R = scale u (liftQ x) ∧ W = projK x

def Joint (h : ℝ) (Q : Tri ℝ) (T : Tri K) : Prop :=
  form h Q = 0 ∧ Q ≠ 0 ∧
    ∀ s ∈ 𝓝 Q, ∀ t ∈ 𝓝 T, ∃ X Y : Tri ℝ, ∃ U V : Tri K,
      X ∈ s ∧ Y ∈ s ∧ U ∈ t ∧ V ∈ t ∧ PairPoint X U ∧ PairPoint Y V ∧
      form h X = 0 ∧ form h Y = 0 ∧ ¬Aligned X Y

theorem tip_limit {h : ℚ} {y z : ℕ → ℚ}
    (hp : ∀ k, Plane h 1 (y k) (z k)) (hy : ∀ k, Val (y k) 0) (hz : ∀ k, z k ≠ 0)
    (hv : ∀ k : ℕ, (k:ℤ) ≤ v (z k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => projK (1,y (φ k),z (φ k))) atTop (𝓝 tip0) := by
  have m : ∀ k, (y k : K) ∈ Metric.sphere (0:K) 1 := fun k => by
    simpa only [Metric.mem_sphere, dist_zero_right] using norm_unit _ (hy k)
  obtain ⟨L,hL,φ,hφ,hφ'⟩ := (isCompact_sphere (0:K) 1).tendsto_subseq m
  have hY : Tendsto (fun k => (y (φ k) : K)) atTop (𝓝 L) := hφ'
  have hZ := (last_vanish hz hv).comp hφ.tendsto_atTop
  have hT : Tendsto (fun k => ((1:K),(y (φ k):K),(z (φ k):K))) atTop (𝓝 (1,L,0)) :=
    tendsto_const_nhds.prodMk_nhds (hY.prodMk_nhds hZ)
  have hc : Continuous (form (h:K)) := by unfold form sum dual; fun_prop
  have hf : form (h:K) (1,L,0) = 0 := by
    apply tendsto_nhds_unique ((hc.tendsto _).comp hT)
    have H : (fun k => form (h:K) (1,y (φ k),z (φ k))) = fun _ => 0 :=
      funext (fun k => tip_plane (hp _))
    change Tendsto (fun k => form (h:K) (1,y (φ k),z (φ k))) atTop (𝓝 0)
    rw [H]
    exact tendsto_const_nhds
  have hl := tip_only hf (by simpa only [Metric.mem_sphere, dist_zero_right] using hL)
  subst L
  refine ⟨φ,hφ,?_⟩
  simpa only [projK, Rat.cast_one,tip0] using hT

theorem joint_of_tips {h : ℚ} (H : ∀ k, Tip h k) :
    ∃ Q : Tri ℝ, Joint (h:ℝ) Q tip0 := by
  classical
  unfold Tip at H
  choose y z hz using H
  let U : ℕ → Tri ℝ := fun k => unitQ 1 (y k) (z k)
  have hm : ∀ k, mass (U k) = 1 := fun _ => unitQ_mass _ _ one_ne_zero
  have hf : ∀ k, form (h:ℝ) (U k) = 0 := fun k => unitQ_plane (hz k).1
  have hr (k : ℕ) : PairPoint (U k) (projK (1,y k,z k)) :=
    ⟨(1,y k,z k),_,inv_ne_zero (mass_pos _ _ one_ne_zero).ne',rfl,rfl⟩
  obtain ⟨ψ,hψ,hK⟩ := tip_limit (fun i => (hz i).1) (fun i => (hz i).2.1)
    (fun i => (hz i).2.2.1) (fun i => (hz i).2.2.2)
  obtain ⟨q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun k => mass_box (hm (ψ k)))
  let ι := ψ ∘ φ
  have him := (hψ.comp hφ).tendsto_atTop
  have ht' : Tendsto (U ∘ ι) atTop (𝓝 q) := ht
  have hc : Continuous (form (h:ℝ)) := by unfold form sum dual;fun_prop
  have hc' : Continuous mass := by unfold mass;fun_prop
  have hh : form (h:ℝ) q = 0 := tendsto_nhds_unique ((hc.tendsto q).comp ht') (by
    simpa only [Function.comp_def,hf] using (tendsto_const_nhds (x:=(0:ℝ))
      (f:=(atTop : Filter ℕ))))
  have hh' : mass q = 1 := tendsto_nhds_unique ((hc'.tendsto q).comp ht') (by
    simpa only [Function.comp_def,hm] using (tendsto_const_nhds (x:=(1:ℝ))
      (f:=(atTop : Filter ℕ))))
  have hq : q ≠ 0 := by intro he; rw [he] at hh';norm_num [mass] at hh'
  refine ⟨q,hh,hq,?_⟩
  intro s hs t ht
  have hne : ∀ᶠ k in atTop, U (ι k) ∈ s ∧ projK (1,y (ι k),z (ι k)) ∈ t :=
    (ht'.eventually hs).and ((hK.comp hφ.tendsto_atTop).eventually ht)
  obtain ⟨i,hi,hi'⟩ := hne.exists
  let D := v (z (ι i))
  obtain ⟨j,⟨hj,hj'⟩,hj''⟩ := (hne.and (him.eventually (eventually_gt_atTop D.natAbs))).exists
  have hlow := (hz (ι j)).2.2.2
  change D.natAbs < ι j at hj''
  have hlt : v (z (ι i)/1) < v (z (ι j)/1) := by simp only [div_one]; change D < _; omega
  exact ⟨U (ι i),U (ι j),_,_,hi,hj,hi',hj',hr _,hr _,hf _,hf _,
    unitQ_distinct one_ne_zero one_ne_zero hlt⟩

theorem Joint.rotate {h : ℝ} {Q : Tri ℝ} {T : Tri K} (hc : Joint h Q T) :
    Joint h (rot Q) (rot T) := by
  refine ⟨(rotate_form h Q).trans hc.1,fun he => hc.2.1 (congrArg (fun s => rot (rot s)) he),?_⟩
  intro s hs t ht
  have hr : ContinuousAt (rot (R:=ℝ)) Q := by unfold rot;fun_prop
  have hk : ContinuousAt (rot (R:=K)) T := by unfold rot;fun_prop
  obtain ⟨X,Y,U,V,hx,hy,hu,hv,hp,hq,hF,hG,hne⟩ :=
    hc.2.2 (rot ⁻¹' s) (hr hs) (rot ⁻¹' t) (hk ht)
  have H (R : Tri ℝ) (W : Tri K) (z : PairPoint R W) : PairPoint (rot R) (rot W) := by
    obtain ⟨r,u,ha,rfl,rfl⟩ := z
    exact ⟨rot r,u,ha,rfl,rfl⟩
  exact ⟨rot X,rot Y,rot U,rot V,hx,hy,hu,hv,H _ _ hp,H _ _ hq,
    (rotate_form _ _).trans hF,(rotate_form _ _).trans hG,fun h => hne (rot_aligned (rot_aligned h))⟩

#print axioms tip_limit
#print axioms joint_of_tips
#print axioms Joint.rotate
end
end DotsLift.Chord.Live
