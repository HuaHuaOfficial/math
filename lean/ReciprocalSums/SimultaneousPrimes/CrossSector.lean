import ReciprocalSums.SimultaneousPrimes.CrossRows
import ReciprocalSums.SimultaneousPrimes.CrossAngular

/-! A single open sector for a prescribed pair of real coordinate intervals.
The auxiliary determinant 32 only parameterizes planar neighborhoods; it
does not select the number field, which has the requested discriminant. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.PrimesInNumberFields
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {k : ℕ} {F : Forms k} {D : Frame k}
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}

open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle MeasureTheory ReciprocalSums.CrossSector
variable {σ τ : E →+* ℂ} {s t : ℝ} {β : 𝓞 E} {c : Ideal (𝓞 E)}

theorem real_pair (hE : Module.finrank ℚ E = 2) (h : Nondegenerate F)
    (ho : 0 < orient e β) (hβ : β^2=(disc F:𝓞 E)) :
    ∃ (σ τ : E →+* ℂ) (s t : ℝ), PlacePair σ τ ∧ s ≠ t ∧
      (∀ α, σ (incl E α) = (arch e β s α:ℂ)) ∧
      (∀ α, τ (incl E α) = (arch e β t α:ℂ)) := by
  obtain ⟨σ,τ,hs,hu⟩ := Finset.card_eq_two.mp
    (show #(univ : Finset (E →+* ℂ)) = 2 by rw [card_univ,NumberField.Embeddings.card,hE])
  have hall (υ : E →+* ℂ) : υ = σ ∨ υ = τ := by
    have hv := mem_univ υ
    rwa [hu,mem_insert,mem_singleton] at hv
  let r := Real.sqrt (disc F:ℝ)
  have hd : 0 < (disc F:ℝ) := by exact_mod_cast h.positive
  have hr (υ : E →+* ℂ) :
      υ (incl E β) = (r:ℂ) ∨ υ (incl E β) = ((-r:ℝ):ℂ) := by
    have rh := congrArg (υ.comp (incl E)) hβ
    simp only [RingHom.comp_apply,map_pow,map_intCast] at rh
    have hz : (r:ℂ)^2 = (disc F:ℂ) := by exact_mod_cast (show r^2 = (disc F:ℝ) from Real.sq_sqrt hd.le)
    rw [← sub_eq_zero,← sub_eq_zero (a:=υ _),← mul_eq_zero, Complex.ofReal_neg]
    linear_combination rh - hz
  obtain ⟨a,_,ea⟩ : ∃ a : ℝ, (a = r ∨ a = -r) ∧ σ (incl E β) = (a:ℂ) := by
    rcases hr σ with u|u
    · exact ⟨r,.inl rfl,u⟩
    · exact ⟨-r,.inr rfl,u⟩
  obtain ⟨b,_,eb⟩ : ∃ b : ℝ, (b = r ∨ b = -r) ∧ τ (incl E β) = (b:ℂ) := by
    rcases hr τ with u|u
    · exact ⟨r,.inl rfl,u⟩
    · exact ⟨-r,.inr rfl,u⟩
  have asig := arch_of_root ho ea
  have atau := arch_of_root ho eb
  refine ⟨σ,τ,a,b,⟨hs,hall,fun z => by simp [asig z,atau z]⟩,?_,asig,atau⟩
  rintro rfl
  exact hs (IsFractionRing.ringHom_ext (A:=𝓞 E) (fun α => (asig α).trans (atau α).symm))

theorem signed_points (hs : PlacePair σ τ) (z : 𝓞 E) :
    (points σ τ z).1 * (points σ τ z).2 = (Algebra.norm ℤ z:ℤ) := by
  have hu : (univ : Finset (E →+* ℂ)) = {σ,τ} := by
    ext f
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact hs.2.1 _
  have he : ((Algebra.norm ℤ z:ℤ):ℂ)=σ (incl E z)*τ (incl E z) := by
    have hq := Algebra.norm_eq_prod_embeddings ℚ ℂ (z:E)
    rw [eq_ratCast] at hq
    rw [← Rat.cast_intCast (α:=ℂ),Algebra.coe_norm_int,hq]
    rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom E ℂ)
      (fun f => f (incl E z)) (fun φ => φ (z:E)) (fun _ => rfl)]
    rw [hu,prod_pair hs.1]
  have hr := congrArg Complex.re he
  simp only [Complex.intCast_re,Complex.mul_re,(hs.2.2 z).1,zero_mul,sub_zero] at hr
  exact hr.symm

theorem inscribe {U : Set RP} (hu : IsOpen U) {p : RP}
    (hm : p ∈ U) (ha : 0 < p.1) (hb : p.2 < 0) :
    ∃ W : Set RP, W ⊆ U ∧ Quadrant W ∧ Slim W := by
  let T := {z : RP | 0 < z.1 ∧ z.2 < 0}
  have hT : IsOpen T := by
    change IsOpen ({z : RP | 0 < z.1} ∩ {z : RP | z.2 < 0})
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd continuous_const)
  have h32 : 32 ≤ (32:ℕ) := le_rfl
  let H := (p.1 - p.2)/gap 32
  have hH : 0 < H := div_pos (by linarith) (gap_pos h32)
  let A := planar H (H*plusRoot 32) H (H*minusRoot 32)
  let a := p.1/H - plusRoot 32
  have hA : A (a,1) = p := by
    unfold A a
    rw [planar_apply]
    have he : H*(plusRoot 32-minusRoot 32) = p.1 - p.2 := by
      rw [(root_pair h32).1]
      exact div_mul_cancel₀ _ (gap_pos h32).ne'
    ext <;> dsimp only <;> field_simp
    <;> nlinarith only [he]
  have hm' : (a,1) ∈ A ⁻¹' (U ∩ T) := by rw [Set.mem_preimage,hA]; exact ⟨hm,ha,hb⟩
  have hv := (hu.inter hT).preimage (LinearMap.continuous_of_finiteDimensional A)
  obtain ⟨δ,hδ,he⟩ := Metric.isOpen_iff.mp hv _ hm'
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn (show a - δ/3 < a + δ/3 by linarith)
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (show (0:ℝ)<δ/3 by linarith)
  have hh : 0 < η := by exact_mod_cast hη
  have ht : target 32 w η H ⊆ U ∩ T := by
    rintro _ ⟨z,hz,rfl⟩
    apply he
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_lt,abs_lt]
    change (-δ < z.1-a ∧ z.1-a < δ) ∧ (-δ < z.2-1 ∧ z.2-1 < δ)
    obtain ⟨hx,hy⟩ := mem_rect.mp hz
    obtain ⟨hx,hx'⟩ := abs_le.mp hx
    obtain ⟨hy,hy'⟩ := abs_le.mp hy
    constructor <;> constructor <;> linarith
  have hc : IsCompact (rect w η) := isCompact_Icc.prod isCompact_Icc
  have hcv : Convex ℝ (rect w η) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨target 32 w η H,fun _ hz => (ht hz).1,
    ⟨hc.image (LinearMap.continuous_of_finiteDimensional _),
      hcv.linear_image _,?_,fun _ hz => (ht hz).2⟩,
    fun _ hp hf => target_tight h32 hH hp hh hf⟩
  rw [target_vol h32 hH hh]
  have := gap_pos h32
  positivity

def imageAt (N : NormPlane F e) (σ τ : E →+* ℂ) (x y : ℝ) : RP :=
  (x*(points σ τ N.u).1 + y*(points σ τ N.v).1,
   x*(points σ τ N.u).2 + y*(points σ τ N.v).2)

theorem image_point (N : NormPlane F e) (σ τ : E →+* ℂ) (x y : ℤ) :
    points σ τ (N.point x y) = imageAt N σ τ x y := by
  simp [points,NormPlane.point,imageAt,zsmul_eq_mul]

theorem image_law (N : NormPlane F e) (hs : PlacePair σ τ)
    (hf : Nondegenerate F) :
    (∀ x y : ℝ, (imageAt N σ τ x y).1 * (imageAt N σ τ x y).2 =
      -(N.charge:ℝ) * V F x y none) ∧
    (points σ τ N.u).1 * (points σ τ N.v).2 -
      (points σ τ N.v).1 * (points σ τ N.u).2 ≠ 0 := by
  let A := (points σ τ N.u).1
  let B := (points σ τ N.v).1
  let C := (points σ τ N.u).2
  let D := (points σ τ N.v).2
  have hx (x y : ℤ) :
      ((x:ℝ)*A+y*B)*((x:ℝ)*C+y*D) = -(N.charge:ℝ)*V F (x:ℝ) y none := by
    have hj := signed_points hs (N.point x y)
    rw [image_point,N.norm_point] at hj
    simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_id,
      Int.cast_neg,Int.cast_natCast,V] at hj
    exact hj
  have hu := hx 1 0
  have hv := hx 0 1
  have hw := hx 1 1
  simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add,
    V,one_pow,mul_one,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu hv hw
  have hcross : A*D+B*C = -(N.charge:ℝ) * (F.b:ℝ) := by linear_combination hw - hu - hv
  constructor
  · intro x y
    change (x*A+y*B)*(x*C+y*D) = _
    rw [V]
    linear_combination x^2*hu + x*y*hcross + y^2*hv
  · have hd : 0 < (disc F:ℝ) := by exact_mod_cast hf.positive
    have hq : 0 < (N.charge:ℝ) := by exact_mod_cast N.pos
    have hz : (A*D-B*C)^2 = (N.charge:ℝ)^2*(disc F:ℝ) := by
      rw [show (A*D-B*C)^2=(A*D+B*C)^2-4*(A*C)*(B*D) by ring,hcross,hu,hv,disc]
      push_cast
      ring
    exact fun he => ne_of_gt (mul_pos (pow_pos hq 2) hd)
      (by rw [← hz,show A*D-B*C=0 from he]; norm_num)

def rectangle (D : Frame k) : Set RP :=
  Set.Ioo (D.u₀:ℝ) (D.u₁:ℝ) ×ˢ Set.Ioo (D.v₀:ℝ) (D.v₁:ℝ)

def openSite (D : Frame k) (B : ℕ) (x y : ℤ) : Prop :=
  ((D.u₀:ℝ)*B < x ∧ (x:ℝ) < (D.u₁:ℝ)*B) ∧ ((D.v₀:ℝ)*B < y ∧ (y:ℝ) < (D.v₁:ℝ)*B)

theorem pull_window (N : NormPlane D.forms e)
    (hD : Admissible D) (hp : PlacePair σ τ)
    {x₀ y₀ : ℝ} (hi : (x₀,y₀) ∈ rectangle D)
    (hs : 0 < (imageAt N σ τ x₀ y₀).1) (ht : (imageAt N σ τ x₀ y₀).2 < 0)
    {H : ℕ} (hH : 0 < H) :
    ∃ W : Set RP, Quadrant W ∧ Slim W ∧
      ∀ B : ℕ, 0 < B → ∀ x y : ℤ,
        pts σ τ (H*B) (N.point x y) ∈ W → openSite D B x y := by
  let a := (points σ τ N.u).1
  let b := (points σ τ N.v).1
  let c := (points σ τ N.u).2
  let d := (points σ τ N.v).2
  have hd : a*d-b*c ≠ 0 := (image_law N hp hD.regular).2
  have hk : 0 < (H:ℝ) := by exact_mod_cast hH
  let f (z : RP) : RP :=
    (H*(d*z.1-b*z.2)/(a*d-b*c),H*(a*z.2-c*z.1)/(a*d-b*c))
  have hf : Continuous f := by unfold f; fun_prop
  have hu : IsOpen (f ⁻¹' rectangle D) := (isOpen_Ioo.prod isOpen_Ioo).preimage hf
  let p : RP := (H:ℝ)⁻¹ • imageAt N σ τ x₀ y₀
  have hm : f p = (x₀,y₀) := by
    change ((H:ℝ)* (d*((H:ℝ)⁻¹*(x₀*a+y₀*b))-b*((H:ℝ)⁻¹*(x₀*c+y₀*d)))/(a*d-b*c),
      (H:ℝ)*(a*((H:ℝ)⁻¹*(x₀*c+y₀*d))-c*((H:ℝ)⁻¹*(x₀*a+y₀*b)))/(a*d-b*c))=_
    apply Prod.ext <;> dsimp only <;> apply (div_eq_iff hd).mpr <;> field_simp <;> ring
  have hpm : p ∈ f ⁻¹' rectangle D := by rwa [Set.mem_preimage,hm]
  obtain ⟨W,hw,hq,hs'⟩ := inscribe hu hpm (mul_pos (inv_pos.mpr hk) hs)
    (mul_neg_of_pos_of_neg (inv_pos.mpr hk) ht)
  refine ⟨W,hq,hs',?_⟩
  intro B hB x y h
  have hb : 0 < (B:ℝ) := by exact_mod_cast hB
  have he : f (pts σ τ (H*B) (N.point x y)) = ((x:ℝ)/B,(y:ℝ)/B) := by
    rw [pts,image_point,Nat.cast_mul]
    change ((H:ℝ)* (d*(((H:ℝ)*B)⁻¹*(x*a+y*b))-b*(((H:ℝ)*B)⁻¹*(x*c+y*d)))/(a*d-b*c),
      (H:ℝ)*(a*(((H:ℝ)*B)⁻¹*(x*c+y*d))-c*(((H:ℝ)*B)⁻¹*(x*a+y*b)))/(a*d-b*c))=_
    apply Prod.ext <;> dsimp only <;> apply (div_eq_iff hd).mpr <;> field_simp <;> ring
  have hw' := hw h
  rw [Set.mem_preimage,he] at hw'
  exact ⟨⟨(lt_div_iff₀ hb).mp hw'.1.1,(div_lt_iff₀ hb).mp hw'.1.2⟩,
         ⟨(lt_div_iff₀ hb).mp hw'.2.1,(div_lt_iff₀ hb).mp hw'.2.2⟩⟩

theorem window_estimate (N : NormPlane D.forms e)
    (hD : Admissible D) (hE : Module.finrank ℚ E = 2)
    (hβ : β^2 = (disc D.forms:𝓞 E)) (ho : 0 < orient e β)
    (hc : c ≠ 0) {H : ℕ} (hH : 0 < H) :
    ∃ (σ τ : E →+* ℂ) (W : Set RP), Estimate σ τ c W ∧
      ∀ B : ℕ, 0 < B → ∀ x y : ℤ,
        pts σ τ (H*B) (N.point x y) ∈ W → openSite D B x y := by
  obtain ⟨σ,τ,s,t,hp,hn,hσ,hτ⟩ := real_pair hE hD.regular ho hβ
  obtain ⟨x,hx,hx'⟩ := exists_between (show (D.u₀:ℝ)<D.u₁ by exact_mod_cast hD.area.2.1)
  obtain ⟨y,hy,hy'⟩ := exists_between (show (D.v₀:ℝ)<D.v₁ by exact_mod_cast hD.area.2.2.2)
  have hi : (x,y) ∈ rectangle D := ⟨⟨hx,hx'⟩,hy,hy'⟩
  have hq := hD.closure x y hx.le hx'.le hy.le hy'.le none
  have hneg : (imageAt N σ τ x y).1 * (imageAt N σ τ x y).2 < 0 := by
    rw [(image_law N hp hD.regular).1]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast N.pos)) hq
  rcases mul_neg_iff.mp hneg with h|h
  · obtain ⟨W,hW,hsl,hb⟩ := pull_window N hD hp hi h.1 h.2 hH
    exact ⟨σ,τ,W,estimate hE hc hp ho hn hσ hτ hW hsl,hb⟩
  · have hp' : PlacePair τ σ :=
      ⟨hp.1.symm,fun υ => (hp.2.1 υ).symm,fun z => (hp.2.2 z).symm⟩
    obtain ⟨W,hW,hsl,hb⟩ := pull_window N hD hp' hi h.2 h.1 hH
    exact ⟨τ,σ,W,estimate hE hc hp' ho hn.symm hτ hσ hW hsl,hb⟩

end ReciprocalSums.CrossKai
