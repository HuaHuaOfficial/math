import ReciprocalSums.Diophantine.OrbitReach
import ReciprocalSums.RationalRepresentation.Tile

namespace ReciprocalSums.RationalRepresentation
open ReciprocalSums.Chord ReciprocalSums.Chord.Live Filter Topology Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {I : Type*} [Fintype I] {i j k : I} {a b : ℚ} {x y : I → ℝ}


variable [DecidableEq I] {U : Tri ℝ}

omit [DecidableEq I] in
theorem level.pick_pos {a b : ℝ} (h : level a b x) (i j k : I) : Bright (pick i j k x) :=
  ⟨h.1 i,h.1 j,h.1 k⟩

theorem Three.stir {r : I → ℚ} (h : Three i j k) (hr : level a b r) (ht : tags i j r)
    (hp : Bright U) (hne : U.1 ≠ U.2.1)
    (hs : sum U = sum (pick i j k (lift r))) (hb : recsum U = recsum (pick i j k (lift r))) :
    patch i j k (lift r) U ∈ cloud a b i j := by
  let A := r i + r j + r k
  let B := (r i)⁻¹ + (r j)⁻¹ + (r k)⁻¹
  have h₁ : sum U = (A:ℝ) := hs.trans (by simp [A,sum,pick,lift])
  have h₂ : recsum U = (B:ℝ) := hb.trans (by simp [B,recsum,pick,lift])
  have H := same_leaf (hr.1 i) (hr.1 j) (hr.1 k) ht.1 ht.2.1
    (ht.2.2 k h.ki h.kj) rfl rfl hp hne h₁ h₂
  rw [cloud,mem_closure_iff_nhds]
  intro s hS
  have hc : ContinuousAt (fun V => patch i j k (lift r) V) U :=
    cont_patch.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hd : ContinuousAt (fun V : Tri ℝ => V.1-V.2.1) U := by fun_prop
  have ha : ∀ᶠ V in 𝓝 U, patch i j k (lift r) V ∈ s ∧ V.1-V.2.1 ≠ 0 :=
    (hc.eventually hS).and (hd.eventually_ne (sub_ne_zero.mpr hne))
  obtain ⟨_,⟨hm,hn⟩,hbright,hX,hY,u,rfl,hcoat⟩ := mem_closure_iff_nhds.mp H _ ha
  have hu : 0<u.1 ∧ 0<u.2.1 ∧ 0<u.2.2 := by
    simp only [Bright,liftQ] at hbright
    exact_mod_cast hbright
  have hdif : u.1 ≠ u.2.1 := by
    have hh := sub_ne_zero.mp hn
    simp only [liftQ] at hh
    exact_mod_cast hh
  have he : u.1+u.2.1+u.2.2=A := by
    simp only [sum,liftQ] at hX
    exact_mod_cast hX
  have hf : u.1⁻¹+u.2.1⁻¹+u.2.2⁻¹=B := by
    simp only [recsum,liftQ] at hY
    exact_mod_cast hY
  exact ⟨_,hm,_,lift_patch r u,h.level_patch hr hu he hf,
    h.tag_patch ht hdif ((shell_eq hu.1.ne').mp hcoat.1)
      ((shell_eq hu.2.1.ne').mp hcoat.2.1) ((shell_eq hu.2.2.ne').mp hcoat.2.2)⟩

omit [Fintype I] [DecidableEq I] in
theorem moving_arc {A B : (I → ℝ) → ℝ} (ha : ContinuousAt A x) (hb : ContinuousAt B x)
    (hp : Bright U) (hn : U.1 ≠ U.2.1)
    (hs : sum U = A x) (ht : recsum U = B x) :
    ∃ F : (I → ℝ) → Tri ℝ, F x=U ∧ ContinuousAt F x ∧
      ∀ᶠ y in 𝓝 x, Bright (F y) ∧ (F y).1 ≠ (F y).2.1 ∧ sum (F y)=A y ∧ recsum (F y)=B y := by
  obtain ⟨e,he,hu⟩ : ∃ e : ℝ, e^2=1 ∧ 0<e*(U.1-U.2.1) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,one_pow _,by linarith⟩
  let z := U.2.2
  let F := fun y => arc (A y) (B y) e z
  obtain ⟨hz,h₁,h₂,h₃⟩ := at_live hp hs ht hn
  have hc : ContinuousAt (fun y => B y-z⁻¹) x := hb.sub continuousAt_const
  have hD : ContinuousAt (fun y => disc (A y) (B y) z) x := by
    unfold disc
    exact ((ha.sub continuousAt_const).pow 2).sub
      ((continuousAt_const.mul (ha.sub continuousAt_const)).div hc h₂.ne')
  refine ⟨F,arc_sep hp hs ht he hu,?_,?_⟩
  · unfold F arc
    fun_prop
  filter_upwards [(ha.sub (continuousAt_const (y:=z))).eventually (lt_mem_nhds h₁),
    hc.eventually (lt_mem_nhds h₂),hD.eventually (lt_mem_nhds h₃)] with y hy hq hd
  have hl : live (A y) (B y) z := ⟨hz,hy,hq,hd⟩
  have hF := (arc_bright hl he).1
  exact ⟨hF,sub_ne_zero.mp (right_ne_zero_of_mul (arc_bright hl he).2.ne'),
    arc_sum,form_recsum hF arc_sum (arc_on hl he)⟩

theorem Three.propagate {a b : ℚ} (h : Three i j k) (hx : x ∈ cloud a b i j)
    (hpos : ∀ i, 0 < x i) (hp : Bright U) (hne : U.1 ≠ U.2.1)
    (hs : sum U = sum (pick i j k x)) (hb : recsum U = recsum (pick i j k x)) :
    patch i j k x U ∈ cloud a b i j := by
  have hA : ContinuousAt (fun y => sum (pick i j k y)) x := by unfold sum pick;fun_prop
  have hB : ContinuousAt (fun y => recsum (pick i j k y)) x := by
    have hc (r : I) : ContinuousAt (fun y : I→ℝ => (y r)⁻¹) x :=
      (continuous_apply r).continuousAt.inv₀ (hpos r).ne'
    exact ((hc i).add (hc j)).add (hc k)
  obtain ⟨F,hF,hc,hw⟩ := moving_arc hA hB hp hne hs hb
  rw [cloud,mem_closure_iff_nhds]
  intro s hS
  obtain ⟨V,hV,ho,hpV⟩ := mem_nhds_iff.mp hS
  have hg : ContinuousAt (fun y => patch i j k y (F y)) x :=
    cont_patch.continuousAt.comp (continuousAt_id.prodMk_nhds hc)
  have hv : ∀ᶠ y in 𝓝 x, patch i j k y (F y) ∈ V :=
    hg.eventually (ho.mem_nhds (by dsimp only; rw [hF]; exact hpV))
  obtain ⟨_,⟨hy,hp',hne',hs',hb'⟩,r,rfl,hr,ht⟩ :=
    mem_closure_iff_nhds.mp hx _ (hv.and hw)
  obtain ⟨z,hz,htz⟩ := mem_closure_iff_nhds.mp (h.stir hr ht hp' hne' hs' hb') V (ho.mem_nhds hy)
  exact ⟨z,hV hz,htz⟩

end
end ReciprocalSums.RationalRepresentation
