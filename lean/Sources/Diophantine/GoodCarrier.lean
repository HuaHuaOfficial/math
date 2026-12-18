import ReceiverFreyAtlas
import DotsModelFinite

/-! Red89a. Remove exactly the common local order from three analytic
coordinates. The operation at a rational germ preserves its rational
jets. No assumption of transversality or of a simple pole at infinity. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open DotsMod UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold Classical

variable {a b z : ℂ} {F G : ℂ → T} {U V W : T}

lemma refl (u : T) : Same u u := ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩

lemma flip (h : Same U V) : Same V U := by
  obtain ⟨x,hx,h⟩ := h
  exact ⟨x⁻¹,inv_ne_zero hx,fun i => by rw [h,inv_mul_cancel_left₀ hx]⟩

lemma chain (h : Same U V) (g : Same V W) : Same U W := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,g⟩ := g
  exact ⟨x*y,mul_ne_zero hx hy,fun i => by rw [h,g,mul_assoc]⟩

lemma zero_iff (h : Same U V) (i : Fin 3) : U i=0 ↔ V i=0 := by
  obtain ⟨x,hx,h⟩ := h
  rw [h,mul_eq_zero,or_iff_right hx]

lemma carried (h : Same U V) (g : Cubic a b V) : Cubic a b U := by
  obtain ⟨x,hx,h⟩ := h
  unfold Cubic at g ⊢
  rw [h,h,h]
  linear_combination x^3*g

lemma closed {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → T}
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (U i)))
    (hv : ∀ i, Tendsto (fun t => v t i) l (𝓝 (V i))) (hu' : U≠0) (hv' : V≠0)
    (h : ∀ᶠ x in l, Same (u x) (v x)) : Same U V := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv'
  change V j ≠ 0 at hj
  have he (i : Fin 3) : U i * V j = U j * V i := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hu i).mul (hv j)) ((hu j).mul (hv i)) ?_
    filter_upwards [h] with t ht
    obtain ⟨c,hc,ht⟩ := ht
    rw [ht,ht]
    ring
  have hne : U j≠0 := by
    intro hz
    apply hu'
    funext i
    exact (mul_eq_zero.mp ((he i).trans (by rw [hz,zero_mul]))).resolve_right hj
  exact ⟨U j/V j,div_ne_zero hne hj,fun i => by
    rw [div_mul_eq_mul_div,eq_div_iff hj]
    exact he i⟩

lemma cubic_limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → T}
    (hu : ∀ i, Tendsto (fun t => u t i) l (𝓝 (U i)))
    (h : ∀ᶠ x in l, Cubic a b (u x)) : Cubic a b U :=
  tendsto_nhds_unique_of_eventuallyEq
    ((((hu 1).pow 2).mul (hu 2)).add (((hu 0).mul (hu 1)).mul (hu 2)))
    ((((hu 0).pow 3).add ((tendsto_const_nhds.mul ((hu 0).pow 2)).mul (hu 2))).add
      ((tendsto_const_nhds.mul (hu 0)).mul ((hu 2).pow 2))) h

lemma divide (hg : Gamma F z) (h₂ : ¬ ∀ᶠ t in 𝓝 z, F t 2=0) :
    ∃ (n : ℕ) (G : ℂ → T), Gamma G z ∧ G z ≠ 0 ∧
      ∀ᶠ t in 𝓝 z, ∀ i, F t i = (t-z)^n * G t i := by
  let d := fun i => analyticOrderAt (fun t => F t i) z
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have htop : d 2 ≠ ⊤ := fun h => h₂ (analyticOrderAt_eq_top.mp h)
  have hfin : d i ≠ ⊤ := (lt_of_le_of_lt (hi 2 (Finset.mem_univ _)) (lt_top_iff_ne_top.mpr htop)).ne
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have step (j : Fin 3) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ (j=i → g z≠0) ∧
       ∀ᶠ t in 𝓝 z, F t j = (t-z)^n * g t := by
    by_cases h : j=i
    · subst j
      obtain ⟨g,hg',hz,ht⟩ := (hg i).analyticOrderAt_eq_natCast.mp hn.symm
      exact ⟨g,hg',fun _ => hz,ht⟩
    have hle : (n:ℕ∞) ≤ d j := hn.le.trans (hi j (Finset.mem_univ _))
    obtain ⟨g,hg',ht⟩ := (natCast_le_analyticOrderAt (hg j)).mp hle
    exact ⟨g,hg',fun hj => (h hj).elim,ht⟩
  choose g h1 h2 h3 using step
  refine ⟨n,fun t j => g j t,h1,fun h => h2 i rfl (congrFun h i),?_⟩
  exact eventually_all.mpr h3

lemma divide_local (hg : Gamma F z) (h₂ : ¬ ∀ᶠ t in 𝓝 z, F t 2=0) :
    ∃ G : ℂ → T, Gamma G z ∧ G z ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] z, Same (F t) (G t) := by
  obtain ⟨n,G,hg',h₀,h⟩ := divide hg h₂
  refine ⟨G,hg',h₀,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht he
  exact ⟨_,pow_ne_zero n (sub_ne_zero.mpr he),ht⟩

lemma jet_cancel_one {f : ℂ → ℂ} (ha : AnalyticAt ℂ f 0)
    (h : RJet (fun z => z*f z)) : RJet f := by
  refine ⟨ha,fun n => ?_⟩
  obtain ⟨r,hr⟩ := h.rat (n+1)
  rw [iteratedDeriv_fun_mul (f:=fun t : ℂ => t) contDiffAt_id ha.contDiffAt,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))] at hr
  · rw [iteratedDeriv_fun_id_zero,ite_eq_left rfl,Nat.choose_one_right,Nat.add_sub_cancel,mul_one] at hr
    refine ⟨r/((n+1:ℕ):ℚ),?_⟩
    rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff (show ((n+1:ℕ):ℂ)≠0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),mul_comm]
    exact hr
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero,ite_eq_right hi,mul_zero,zero_mul]

lemma jet_cancel {f g : ℂ → ℂ} (n : ℕ) (hf : RJet f) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), f z=z^n*g z) : RJet g := by
  have hm : RJet (fun z => z^n*g z) := by
    refine ⟨(analyticAt_id.pow n).mul hg,fun j => ?_⟩
    rw [← Filter.EventuallyEq.iteratedDeriv_eq (n:=j) (show f =ᶠ[𝓝 (0:ℂ)] fun z => z^n*g z from he)]
    exact hf.rat j
  clear he hf
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hm
  | succ n ih =>
    apply ih
    apply jet_cancel_one (f:=fun t : ℂ => t^n*g t) ((analyticAt_id.pow n).mul hg)
    simpa only [pow_succ',mul_assoc] using hm

end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.divide
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.jet_cancel
end

/-! Red89b. One global projective map, with the local common order
removed at *every* point on the open upper half-plane. Equivariance
is recovered even at the discarded common zeros, by closedness of
the projective incidence equations. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Atlas.Clear
open DotsMod UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold Classical

variable {a b : ℂ} {N : ℕ} {X J : ℍ → T}

structure Plane (a b : ℂ) (N : ℕ) (X : ℍ → T) : Prop where
  holo : ∀ i, MDiff (fun z => X z i)
  affine : ∃ z, X z 2 ≠ 0
  cubic : ∀ z, Cubic a b (X z)
  moves : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, X (γ • z)=X z

structure Prolong (a b : ℂ) (N : ℕ) (X J : ℍ → T) : Prop where
  local_chart : Local J
  agrees : ∀ z, X z ≠ 0 → Same (J z) (X z)
  cubic : ∀ z, Cubic a b (J z)
  moves : ∀ γ : SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z : ℍ, Same (J (γ • z)) (J z)

variable (p : Plane a b N X)
namespace Plane
include p

lemma puncture (z : ℍ) : ∀ᶠ w in 𝓝[≠] z, X w ≠ 0 := by
  have h : ∀ᶠ w in 𝓝[≠] z, X w 2≠0 := by
    by_contra he
    obtain ⟨w,hw⟩ := p.affine
    exact hw (congrFun (UpperHalfPlane.eq_zero_of_frequently (τ:=z) (p.holo 2) he) w)
  exact h.mono (fun w hw e => hw (congrFun e 2))

lemma at_one (z : ℍ) : ∃ F : ℂ → T,
    Gamma F ↑z ∧ F z ≠ 0 ∧ (X z ≠ 0 → Same (F z) (X z)) ∧
    ∀ᶠ t in 𝓝[≠] (z:ℂ), Same (X (ofComplex t)) (F t) := by
  have ha : Gamma (X ∘ ofComplex) z := fun i => a_of_diff (p.holo i) z
  by_cases hz : X z = 0
  · have hf : ¬ ∀ᶠ t in 𝓝 (z:ℂ), (X ∘ ofComplex) t 2 = 0 := by
      intro he
      have h : ∀ᶠ t in 𝓝 z, X t 2=0 := by
        simpa only [Function.comp_apply,ofComplex_apply] using
          (continuous_coe.tendsto z).eventually he
      obtain ⟨w,hw⟩ := p.affine
      have hi := h.filter_mono (nhdsWithin_le_nhds :
        𝓝[≠] z ≤ 𝓝 z)
      exact hw (congrFun (UpperHalfPlane.eq_zero_of_frequently (τ:=z) (p.holo 2)
        hi.frequently) w)
    obtain ⟨F,hF,h₀,h⟩ := divide_local ha hf
    exact ⟨F,hF,h₀,fun he => (he hz).elim,h⟩
  refine ⟨_,ha,?_,?_,Eventually.of_forall fun t => refl _⟩
  · simpa only [Function.comp_apply,ofComplex_apply] using hz
  · intro _
    rw [Function.comp_apply,ofComplex_apply]
    exact refl _

theorem extend : ∃ J : ℍ → T, Prolong a b N X J := by
  choose F hF h₀ hX h using p.at_one
  have eq (z : ℍ) : ∀ᶠ t in 𝓝[≠] z, Same (X t) (F z t) := by
    have e := (continuous_coe.tendsto z).eventually (eventually_nhdsWithin_iff.mp (h z))
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [e] with t ht he
    have h' : (t:ℂ)≠↑z := fun hn => he (UpperHalfPlane.ext hn)
    simpa only [ofComplex_apply] using ht h'
  have lim (z : ℍ) (i : Fin 3) :
      Tendsto (fun t : ℍ => F z t i) (𝓝 z) (𝓝 (F z z i)) :=
    (hF z i).continuousAt.tendsto.comp (continuous_coe.tendsto z)
  refine ⟨fun z => F z z,?_,hX,?_,?_⟩
  · intro z hz
    let u : ℍ := ⟨z,hz⟩
    refine ⟨F u,hF u,h₀ u,?_⟩
    have ha := eventually_nhdsWithin_iff.mp (h u)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (h₀ u)
    have hb : ∀ᶠ t in 𝓝 z, F u t i≠0 :=
      (hF u i).continuousAt.tendsto.eventually_ne hi
    filter_upwards [ha,hb] with t ht he
    by_cases e : t=z
    · subst t
      rw [ofComplex_apply_of_im_pos hz]
      exact refl _
    have hu := ht e
    have hne : X (ofComplex t) ≠ 0 := fun hw => he ((zero_iff hu i).mp (congrFun hw i))
    exact chain (hX _ hne) hu
  · intro z
    refine cubic_limit (l:=𝓝[≠] z) (u:=fun t : ℍ => F z t)
      (fun i => (lim z i).mono_left nhdsWithin_le_nhds) ?_
    exact (eq z).mono (fun t ht => carried (flip ht) (p.cubic t))
  · intro γ hγ z
    have hc : Continuous (fun z : ℍ => γ • z) :=
      continuous_const_smul (γ : GL (Fin 2) ℝ)
    refine closed (l:=𝓝[≠] z)
      (u:=fun t : ℍ => F (γ • z) ↑(γ • t)) (v:=fun t : ℍ => F z t)
      (fun i => ((lim (γ • z) i).comp (hc.tendsto z)).mono_left nhdsWithin_le_nhds)
      (fun i => (lim z i).mono_left nhdsWithin_le_nhds) (h₀ _) (h₀ _) ?_
    have hd : Tendsto (fun t : ℍ => γ • t) (𝓝[≠] z) (𝓝[≠] (γ • z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hc.tendsto z).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t ht; exact fun e => ht (MulAction.injective γ e)⟩
    filter_upwards [hd.eventually (eq (γ • z)),eq z] with t ht he
    rw [p.moves γ hγ] at ht
    exact chain (flip ht) he

end Plane

end DotsCurve.Center.Receiver.Frey.Atlas.Clear
#print axioms DotsCurve.Center.Receiver.Frey.Atlas.Clear.Plane.extend
end
