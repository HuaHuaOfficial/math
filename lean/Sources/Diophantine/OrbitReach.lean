import DotsOrbitSpan
import DotsOrbitGust

namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {P Q : Tri ℝ} {a b : ℚ} {d f : ℤ} {e z : ℝ}

theorem layer_eq (hp : P ∈ closure (layer a b d f)) :
    sum P = (a:ℝ) ∧ form ((a:ℝ)*b) P = 0 := by
  have h₁ : Continuous (sum (R:=ℝ)) := by unfold sum;fun_prop
  have h₂ : Continuous (form ((a:ℝ)*b)) := by unfold form sum dual;fun_prop
  have hs : IsClosed {x : Tri ℝ | sum x = (a:ℝ) ∧ form ((a:ℝ)*b) x = 0} :=
    (isClosed_eq h₁ continuous_const).inter (isClosed_eq h₂ continuous_const)
  refine closure_minimal (s:=layer a b d f) ?_ hs hp
  exact fun _ hx => ⟨hx.2.1,recsum_form hx.1 hx.2.1 hx.2.2.1⟩

theorem arc_flaps (hc : Joint ((a:ℝ)*b) Q tip0) (he : e^2=1)
    (hz : live a b z) (hu : arc a b e z ∈ closure (layer a b d f)) (δ : ℝ) (hδ : 0 < δ) :
    (∃ w, arc a b e w ∈ closure (layer a b d f) ∧ z-δ < w ∧ w < z) ∧
    (∃ w, arc a b e w ∈ closure (layer a b d f) ∧ z < w ∧ w < z+δ) := by
  let Z := arc (a:ℝ) b e z
  obtain ⟨hP,hsg⟩ := arc_bright hz he
  have h₁ : sum Z = (a:ℝ) := arc_sum
  have h₂ : recsum Z = (b:ℝ) := form_recsum hP h₁ (arc_on hz he)
  have hn : Z.1 ≠ Z.2.1 := by
    intro h
    have hu : 0 < e*(Z.1-Z.2.1) := hsg
    rw [h,sub_self,mul_zero] at hu
    exact lt_irrefl _ hu
  have gap := weighted_gap hP hn
  rw [h₁,h₂] at gap
  have hlocal := local_section (a:=(a:ℝ)) (b:=(b:ℝ)) hP he hsg
  have hδ' : ∀ᶠ x : Tri ℝ in 𝓝 Z, x.2.2 ∈ Ioo (z-δ) (z+δ) :=
    (continuousAt_snd (p:=Z)).snd.eventually (Ioo_mem_nhds
      (show z-δ < z from by linarith) (show z<z+δ from by linarith))
  obtain ⟨X,Y,⟨hx,dx⟩,⟨hy,dy⟩,px,py,l,r⟩ :=
    strong_flaps hP gap.2 h₁ h₂ hu hc he hsg gap.1 _ (hlocal.and hδ')
  have ex := layer_eq px
  have ey := layer_eq py
  exact ⟨⟨X.2.2,by rw [hx ex.1 ex.2]; exact px,dx.1,l⟩,
    ⟨Y.2.2,by rw [hy ey.1 ey.2]; exact py,r,dy.2⟩⟩

theorem reach {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x ≠ y) (hv : v x = v y) (hl : v x < v z)
    (ha : x+y+z = a) (hb : x⁻¹+y⁻¹+z⁻¹=b)
    (hh : e^2=1) (hd : 0 < e*((x:ℝ)-(y:ℝ))) (hp : live a b (P.2.2)) :
    arc a b e P.2.2 ∈ closure (layer a b (v x) (v z)) := by
  have hf : Plane (a*b) x y z := by
    rw [←ha,←hb]
    unfold Plane
    field_simp
    ring
  obtain ⟨Q,hQ⟩ := joint_of_tips (tips hf hx.ne' hy.ne' hz.ne' he hv hl)
  rw [Rat.cast_mul] at hQ
  have bright : Bright (point x y z) := by
    change 0 < (x:ℝ) ∧ 0 < (y:ℝ) ∧ 0 < (z:ℝ)
    exact_mod_cast (show 0<x ∧ 0<y ∧ 0<z from ⟨hx,hy,hz⟩)
  have X : sum (point x y z) = (a:ℝ) := by simp [point,liftQ,sum,←ha]
  have Y : recsum (point x y z) = (b:ℝ) := by simp [point,liftQ,recsum,←hb]
  have sep : (point x y z).1 ≠ (point x y z).2.1 := by
    change (x:ℝ) ≠ (y:ℝ)
    exact_mod_cast he
  apply sweep isClosed_closure (fun _ hr h => arc_flaps hQ hh hr h)
    (at_live bright X Y sep) hp
  rw [arc_sep bright X Y hh hd]
  exact subset_closure ⟨bright,X,Y,(x,y,z),rfl,
    (shell_eq hx.ne').mpr rfl,(shell_eq hy.ne').mpr hv.symm,(shell_eq hz.ne').mpr rfl⟩

theorem same_leaf {x y z : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x ≠ y) (hv : v x = v y) (hl : v x < v z)
    (ha : x+y+z = a) (hb : x⁻¹+y⁻¹+z⁻¹=b)
    (hp : Bright P) (hn : P.1 ≠ P.2.1) (hX : sum P = (a:ℝ)) (hY : recsum P = (b:ℝ)) :
    P ∈ closure (layer a b (v x) (v z)) := by
  have hm : ∃ e : ℝ, e^2=1 ∧ 0<e*(P.1-P.2.1) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    · exact ⟨1,one_pow _,by linarith⟩
  obtain ⟨e,hh,hs⟩ := hm
  have hxy : (x:ℝ) ≠ (y:ℝ) := by exact_mod_cast he
  have hne := mul_ne_zero (left_ne_zero_of_mul hs.ne') (sub_ne_zero.mpr hxy)
  have u := at_live hp hX hY hn
  rw [← arc_sep hp hX hY hh hs]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [hv]
    exact reach (P:=P) hy hx hz he.symm hv.symm (hv ▸ hl)
      (by linarith) (by linarith) hh (by linarith) u
  exact reach (P:=P) hx hy hz he hv hl ha hb hh h u

#print axioms layer_eq
#print axioms arc_flaps
#print axioms reach
#print axioms same_leaf
end
end DotsLift.Chord.Live