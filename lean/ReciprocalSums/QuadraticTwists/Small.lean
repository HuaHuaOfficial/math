import ReciprocalSums.Diophantine.Sample

/-!
# The positive half of the old B image

Use the actual sample table to recover the two projection bounds.
Two distinct negative classes occupy half of the four available colors.
The two positive colors therefore have representatives 1 and 1-m.
-/
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.Diophantine.Cover

variable {m x ε : ℚ} {K : ℕ}

theorem sample_bounds (h : ReciprocalSums.EllipticCurves.Sample K ε m) :
    (∃ c : ℚ, c<0 ∧ AllB m c) ∧ SmallD m ∧ SmallB m := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,s,hy,hm,rfl⟩ := h
  obtain ⟨hn,hd,hb,-⟩ := (s.input plan hy hm).arithmetic plan.probes
  exact ⟨hn,hd,hb⟩

theorem B_shift (hl : m<1) (hx : x≠0) (h : AllB m x) : AllB m ((1-m)*x) :=
  (every_one_iff (mul_ne_zero (sub_pos.mpr hl).ne' hx) hl.ne).mp
    (((every_one_iff hx hl.ne).mpr h).shift1 hx)

private theorem four_colors :
    ∀ a b c d e : Bool × Bool, b≠a → c≠d → a≠c → a≠d → b≠c → b≠d →
      e≠c → e≠d → e=a ∨ e=b := by
  intro a b c d e hba hcd hac had hbc hbd hec hed
  by_contra! h
  have hu := Finset.card_le_univ ({e,b,a,c,d} : Finset (Bool × Bool))
  have hc : ({e,b,a,c,d} : Finset (Bool × Bool)).card=5 := by
    rw [Finset.card_insert_of_notMem (by simp [h.1,h.2,hec,hed]),
      Finset.card_insert_of_notMem (by simp [hba,hbc,hbd]),
      Finset.card_insert_of_notMem (by simp [hac,had]),
      Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
  rw [hc] at hu
  simp at hu

theorem B_positive (s : ReciprocalSums.EllipticCurves.Sample K ε m) (hx : 0<x) (h : AllB m x) :
    IsSquare x ∨ IsSquare (x/(1-m)) := by
  obtain ⟨⟨c,hc,hC⟩,-,f,hf⟩ := sample_bounds s
  obtain ⟨-,hl,-,-,hn,-⟩ := s.gates
  have hp := sub_pos.mpr hl
  have hb : AllB m 1 := (every_one_iff one_ne_zero hl.ne).mp (Every.trivial m)
  have hl' : AllB m (1-m) := by simpa using B_shift hl one_ne_zero hb
  have hd := B_shift hl hc.ne hC
  have hd' := mul_neg_of_pos_of_neg hp hc
  have diff (a b : ℚ) (ha : 0<a) (hb : b<0) (hA : AllB m a) (hB : AllB m b) :
      f a≠f b := fun he =>
    (div_neg_of_pos_of_neg ha hb).not_ge (hf a b ha.ne' hb.ne hA hB he).nonneg
  have h₁ : f (1-m)≠f 1 := fun he => hn
    (by simpa using hf _ _ hp.ne' one_ne_zero hl' hb he)
  have h₂ : f c≠f ((1-m)*c) := fun he => hn
    (by simpa only [mul_div_cancel_right₀ _ hc.ne] using hf _ _ hd'.ne hc.ne hd hC he.symm)
  rcases four_colors _ _ _ _ (f x) h₁ h₂
      (diff _ _ zero_lt_one hc hb hC) (diff _ _ zero_lt_one hd' hb hd)
      (diff _ _ hp hc hl' hC) (diff _ _ hp hd' hl' hd)
      (diff _ _ hx hc h hC) (diff _ _ hx hd' h hd) with he|he
  · exact Or.inl (by simpa using hf _ _ hx.ne' one_ne_zero h hb he)
  exact Or.inr (hf _ _ hx.ne' hp.ne' h hl' he)

end ReciprocalSums.Arithmetic.Twisted
