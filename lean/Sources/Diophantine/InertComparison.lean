import DotsSignSize

/-! CP230. Uniform comparison of the two kernels at an inert prime. -/
noncomputable section
namespace DotsCurve.Inert
open scoped Classical
variable {G : Type*} [AddCommGroup G] {F : G →+ G} {a : ℕ} {X Q : G} {r s : ℤ}

structure Analyzer (F : G →+ G) (a : ℕ) (r s : ℤ) : Prop where
  plus : SignSize F a (r-s)
  minus : SignSize (-F) a (r+s)
  identity : IdentityAt F a

theorem signs (hf : F (F X)=X) (r s : ℤ) :
    scaled F r s X+F (scaled F r s X)= -((r-s) • (X+F X)) ∧
    scaled F r s X-F (scaled F r s X)= (r+s) • (X-F X) := by
  unfold scaled
  rw [map_sub,map_zsmul,map_zsmul,hf,sub_smul,add_smul]
  simp only [smul_add,smul_sub]
  constructor <;> abel

theorem Analyzer.forward (h : Analyzer F a r s) (hf : F (F X)=X)
    (hq : (2^a:ℕ) • Q=X) (hd : delta F Q=0) :
    (2:ℕ) • scaled F r s X=0 := by
  obtain ⟨hp,hm⟩ := signs hf r s
  rw [h.plus.tame hq hd,neg_zero] at hp
  have hh := h.minus.tame hq ((neg_delta F Q).trans hd)
  rw [AddMonoidHom.neg_apply,←sub_eq_add_neg] at hh
  rw [hh] at hm
  rw [←sub_eq_zero.mp hm] at hp
  rw [two_smul,hp]

theorem Analyzer.backward (h : Analyzer F a r s) (hf : F (F X)=X)
    (hq : (2^a:ℕ) • Q=X) (hs : scaled F r s X=0) :
    (8:ℕ) • delta F Q=0 := by
  obtain ⟨hp,hm⟩ := signs hf r s
  rw [hs,map_zero,add_zero,eq_comm,neg_eq_zero] at hp
  rw [hs,map_zero,sub_zero] at hm
  have hu := h.plus.divide hf hq h.identity hp
  have hv := h.minus.divide (by simp [hf]) hq (neg_identity h.identity)
    (by simpa only [AddMonoidHom.neg_apply,←sub_eq_add_neg] using hm.symm)
  rw [neg_delta,AddMonoidHom.neg_apply] at hv
  rw [show (8:ℕ)=4*2 by rfl,←smul_smul,two_smul,
    show delta F Q+delta F Q=(delta F Q+F (delta F Q))+(delta F Q+ -F (delta F Q))
      by abel,smul_add,hu,hv,add_zero]

end DotsCurve.Inert
#print axioms DotsCurve.Inert.Analyzer.forward
#print axioms DotsCurve.Inert.Analyzer.backward