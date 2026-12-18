import AstraJRealizes

/-!
# Detecting coboundaries from the two moving signs

Changing the two square roots independently translates the geometric
half by a single geometric two-torsion point. The resulting coboundary
already vanishes with two-primary coefficients.
-/
noncomputable section
namespace AstraJ
open AstraSelmer (Ω Γ ι sign sign_sq sign_one sign_neg_one sign_inj)
open AstraTwisted AddCommGroup
open scoped Classical
variable {k : Type} [Field k] [CharZero k] {m D u v U V : k} {f g : ZOne m D}
  (hm : m≠0) (hl : m≠1) (hd : D≠0)

include hm hl hd in
theorem Realizes.quotient (hf : f+f=0) (hg : g+g=0) (h : Realizes f u v)
    (h' : Realizes g u v) : Realizes (f+g) 1 0 := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨fun r => z r/w r,fun r hr => ⟨div_ne_zero (hz r hr).1 (hw r hr).1,?_,?_⟩⟩
  · have hn := pow_ne_zero 2 (hw r hr).1
    rw [div_pow,(hz r hr).2.1,←(hw r hr).2.1,div_self hn]
    simp [evalPair]
  intro σ
  rw [map_div₀,(hz r hr).2.2 σ,(hw r hr).2.2 σ,wt_add hm hl hd hr hf hg,AstraSelmer.sign_mul]
  have ht := (hw _ (act_root hr σ)).1
  have hn := AstraSelmer.sign_ne (Ω k) (wt g r σ)
  field_simp
  ring_nf
  simp

include hm hl hd in
theorem prescribed_marks {r : Ω k} (hr : r^2=ι k m) {z w : Ω k}
    (hz : z^2=1) (hw : w^2=1) :
    ∃ P : Geom m D, P+P=0 ∧ z=sign (Ω k) (mark (root (ι k D) r) P) ∧
      w=sign (Ω k) (mark (root (ι k D) (-r)) P) := by
  have ha := emb_zero hm
  have hb := emb_one hl
  have hc := emb_zero hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans (one_pow 2).symm) with rfl|rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans (one_pow 2).symm) with rfl|rfl
  · exact ⟨0,zero_add _,by simp,by simp⟩
  · exact ⟨T ha hb hc hr,double_T _ _ _ _,by rw [mark_T_self,sign_one],
      by rw [mark_T_swap ha hb hc hr,sign_neg_one]⟩
  · exact ⟨T ha hb hc (neg_root hr),double_T _ _ _ _,by rw [mark_T_other ha hb hc hr,sign_neg_one],
      by rw [mark_T_self,sign_one]⟩
  exact ⟨T₀ ha hb hc,double_T₀ _ _ _,
    by rw [mark_T₀ ha hb hc (root_ne hc hb hr),sign_neg_one],
    by rw [mark_T₀ ha hb hc (root_ne hc hb (neg_root hr)),sign_neg_one]⟩

include hm hl hd in
theorem wt_boundary {P : Geom m D} (hP : P+P=0) {r : Ω k} (hr : r^2=ι k m) (σ : Γ k) :
    wt (boundary m D P) r σ = mark (root (ι k D) r) P * mark (root (ι k D) (σ r)) P := by
  have hact : act m D σ P+act m D σ P=0 := by rw [←act_add,hP,act_zero]
  have hp : -P=P := (eq_neg_of_add_eq_zero_left hP).symm
  rw [wt,boundary_apply,sub_eq_add_neg,hp,mark_add (emb_zero hm) (emb_one hl) (emb_zero hd)
    (act_root hr σ) _ _ hact hP]
  exact congrArg (fun t => t*mark (root (ι k D) (σ r)) P)
    (mark_map (r:=r) σ.toRingHom (σ.commutes m) (σ.commutes D) P)

include hm hl hd in
theorem Realizes.trivial (hf : f+f=0) (h : Realizes f 1 0) :
    ∃ P : Geom m D, P+P=0 ∧ boundary m D P=f := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  have he (s : Ω k) (hs : s^2=ι k m) : (z s)^2=1 := by
    simpa [evalPair] using (hz s hs).2.1
  obtain ⟨P,hP,h₁,h₂⟩ := prescribed_marks hm hl hd hr (he _ hr) (he _ (neg_root hr))
  have hB : boundary m D P+boundary m D P=0 := by rw [←map_add,hP,map_zero]
  have hz' (s : Ω k) (hs : s^2=ι k m) :
      z s=sign (Ω k) (mark (root (ι k D) s) P) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hr.symm) with rfl|rfl
    · exact h₁
    exact h₂
  have hh (s : Ω k) (hs : s^2=ι k m) (σ : Γ k) :
      wt (f+boundary m D P) s σ=1 := by
    have hack := (hz s hs).2.2 σ
    rw [hz' s hs,hz' _ (act_root hs σ),←AstraSelmer.sign_mul] at hack
    have hs' : σ (sign (Ω k) (mark (root (ι k D) s) P))=
        sign (Ω k) (mark (root (ι k D) s) P) := by simp [sign]
    rw [hs'] at hack
    rw [wt_add hm hl hd hs hf hB,wt_boundary hm hl hd hP hs,sign_inj _ hack,
      mul_assoc,Int.units_mul_self,mul_one,Int.units_mul_self]
  have hzero := wt_trivial hm hl hd hr (f:=f+boundary m D P)
    (by rw [add_add_add_comm,hf,hB,zero_add]) (hh r hr) (hh _ (neg_root hr))
  exact ⟨P,hP,add_left_cancel (hzero.trans hf.symm)⟩

include hm hl hd in
theorem Realizes.kill {F : primaryZ m D} (hf : F.val+F.val=0) (h : Realizes F.val u v)
    {R : Geom m D} (hR : R ∈ primaryComponent (Geom m D) 2)
    (hr : boundary m D R+boundary m D R=0) (h' : Realizes (boundary m D R) U V)
    (hs : Scaled (1-m) U V u v) : primaryClass m D F=0 := by
  have hw := h.quotient hm hl hd hf hr (h'.scale hs h.norm_ne)
  obtain ⟨T,hT,ht⟩ := hw.trivial hm hl hd (by rw [add_add_add_comm,hf,hr,zero_add])
  have hT' : T ∈ primaryComponent (Geom m D) 2 :=
    mem_primaryComponent.mpr ⟨1,by rw [pow_one,two_smul,hT]⟩
  exact (primaryClass_zero F).mpr ⟨T-R,(primaryComponent _ 2).sub_mem hT' hR,
    by rw [map_sub,ht,add_sub_cancel_right]⟩

include hm hl hd in
theorem Realizes.kill_one {F : primaryZ m D} (hf : F.val+F.val=0) (h : Realizes F.val u v)
    (hs : Scaled (1-m) 1 0 u v) : primaryClass m D F=0 := by
  exact h.kill hm hl hd hf (R:=0) ((primaryComponent _ 2).zero_mem)
    (by rw [map_zero,zero_add]) (by rw [map_zero];exact realizes_zero m D) hs

end AstraJ
#print axioms AstraJ.Realizes.quotient
#print axioms AstraJ.Realizes.trivial
#print axioms AstraJ.Realizes.kill
#print axioms AstraJ.Realizes.kill_one
