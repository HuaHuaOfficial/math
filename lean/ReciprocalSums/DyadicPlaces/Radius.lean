import ReciprocalSums.DyadicPlaces.Transfer

/-! A global infimum of the tagged third coordinate controls the
oscillation of the other four. First the cost for the tagged pair. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
variable {H S T a b c d e : ℚ}

structure FiveMark (H a b c d e : ℚ) : Prop where
  tag : Tags a b c
  hd : 0<d
  he : 0<e
  hs : a+b+c+d+e=4
  hi : 1/a+1/b+1/c+1/d+1/e=H

def values (H : ℚ) : Set ℝ :=
  {x | ∃ a b c d e : ℚ, FiveMark H a b c d e ∧ x=(c:ℝ)}

noncomputable def floorC (H : ℚ) : ℝ := sInf (values H)

lemma FiveMark.lower (m : FiveMark H a b c d e) : floorC H ≤ (c:ℝ) := by
  apply csInf_le _ (show (c:ℝ) ∈ values H from ⟨_,_,_,_,_,m,rfl⟩)
  refine ⟨0,?_⟩
  rintro x ⟨a,b,c,d,e,t,rfl⟩
  exact_mod_cast t.tag.hc.le

lemma FiveMark.bounds (m : FiveMark H a b c d e) : 0<H ∧ 1<H*c ∧ a+b+c≤4 := by
  have h0 := one_div_pos.mpr m.tag.ha
  have h1 := one_div_pos.mpr m.tag.hb
  have h2 := one_div_pos.mpr m.tag.hc
  have h3 := one_div_pos.mpr m.hd
  have h4 := one_div_pos.mpr m.he
  have hh := m.hi
  have ht : 1/c<H := by linarith
  exact ⟨h2.trans ht,(div_lt_iff₀ m.tag.hc).mp ht,by linarith [m.hd,m.he,m.hs]⟩

lemma FiveMark.transfer (m : FiveMark H a b c d e) (h : Shape S T a b c)
    {u : ℚ} (hu : 1<T*u) (hu' : u<S) (hd : 0<disc S T u) : floorC H ≤ (u:ℝ) := by
  apply closed_transfer (P:=Set.Ici (floorC H)) isClosed_Ici h m.tag
    (by linarith [h.hs,m.bounds.2.2]) hu hu' hd
  intro p q z hp ht _
  exact FiveMark.lower (H:=H) (a:=p) (b:=q) (c:=z) (d:=d) (e:=e)
    ⟨ht,m.hd,m.he,by linarith [hp.hs,h.hs,m.hs],by linarith [hp.hi,h.hi,m.hi]⟩

lemma Shape.rotate (h : Shape S T a b c) : Shape S T b c a :=
  ⟨by linarith [h.hs],by linarith [h.hi]⟩

lemma FiveMark.first (m : FiveMark H a b c d e) : floorC H ≤ (a:ℝ) := by
  have h : Shape (a+b+c) (1/a+1/b+1/c) a b c := ⟨rfl,rfl⟩
  have t := m.tag
  obtain ⟨_,_,h₃,h₄⟩ := h.rotate.positive t.hb t.hc t.ha
  exact m.transfer h h₄ h₃ (h.rotate.disc_pos t.hb t.hc t.ha
    (fun eq => t.hn (congrArg (padicNorm 2) eq)))

lemma room (h : Shape S T a b c) (m : FiveMark H a b c d e) :
    ∃ δ : ℚ, 0<δ ∧ 1<T*(c-δ) ∧ c-δ<S ∧ 0<disc S T (c-δ) ∧
      (a-b)^2 ≤ 128*H^2*δ := by
  obtain ⟨ha,hb,hc,_,_,hd⟩ := m.tag
  obtain ⟨hs,ht,hcs,htc⟩ := h.positive ha hb hc
  obtain ⟨hH,hHc,h4⟩ := m.bounds
  have h0 := h.disc_pos ha hb hc hd
  let δ := disc S T c / (2*(S*T))
  have hδ : 0<δ := div_pos h0 (by positivity)
  have eh : δ*(2*(S*T))=disc S T c := div_mul_cancel₀ _ (by positivity)
  have hδc : δ<c := by
    apply (mul_lt_mul_iff_left₀ (show 0 < 2*(S*T) by positivity)).mp
    rw [eh]
    unfold disc
    linarith [mul_pos ht (sq_pos_of_pos hc),mul_pos (mul_pos hs ht) hc]
  have hD : 0<disc S T (c-δ) := by
    unfold disc at eh ⊢
    linarith [mul_pos (mul_pos hδ hs) ht,mul_pos (mul_pos hδ ht) (sub_pos.mpr hδc),
      mul_pos (mul_pos hδ ht) hc]
  have h1 : 1<T*(c-δ) := by
    unfold disc at hD
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ S-(c-δ) by linarith)
      (sub_nonpos.mpr hneg)]
  refine ⟨δ,hδ,h1,by linarith,hD,?_⟩
  have hT : T≤H := by linarith [h.hi,m.hi,one_div_pos.mpr m.hd,one_div_pos.mpr m.he]
  have hst : S*T≤4*H := mul_le_mul (by linarith [h.hs]) hT ht.le (by norm_num)
  have hab : a*b≤16 := by
    nlinarith [mul_nonneg (show 0≤4-a by linarith) hb.le]
  have hEq : c*(a-b)^2=disc S T c*(a*b) := by
    rw [←h.hs,←h.hi]
    unfold disc
    field_simp
    ring
  calc
    (a-b)^2 ≤ H*(c*(a-b)^2) := by linarith [mul_nonneg (sub_pos.mpr hHc).le (sq_nonneg (a-b))]
    _ = H*(disc S T c*(a*b)) := by rw [hEq]
    _ ≤ H*(disc S T c*16) := by gcongr
    _ ≤ 128*H^2*δ := by rw [←eh];linarith [mul_le_mul_of_nonneg_left hst (mul_pos hH hδ).le]

noncomputable def cost (H c : ℚ) : ℝ := 128*(H:ℝ)^2*((c:ℝ)-floorC H)

theorem FiveMark.pair (m : FiveMark H a b c d e) : ((a:ℝ)-b)^2 ≤ cost H c := by
  have h : Shape (a+b+c) (1/a+1/b+1/c) a b c := ⟨rfl,rfl⟩
  obtain ⟨δ,_,hu,hu',hd,hb⟩ := room h m
  have hl := m.transfer h hu hu' hd
  push_cast at hl
  calc
    _ ≤ 128*(H:ℝ)^2*(δ:ℝ) := by exact_mod_cast hb
    _ ≤ cost H c := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end ReciprocalSums.Diophantine.Dyadic
