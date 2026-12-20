import ReciprocalSums.DyadicPlaces.Tags

/-! Closed inequality transport for all positive triples in a single
dyadic tag. Only the starting triple is required to be a tagged one. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
variable {S T a b c : ℚ}

def readZ (S T x : ℚ) : ℚ := (4*(S*T)-x)/(T*(4-x))

lemma rational_recover (h : Shape S T a b c) (t : Tags a b c) (h4 : S ≤ 4) :
    let x := absc S T c
    ∃ η : ℚ, 0 < η ∧ η ≤ d₂ x ∧
      ∀ X Y : ℚ, On (ca (S*T)) (cb (S*T)) X Y → X < 0 → d₂ (x-X) < η →
      let z := readZ S T X
      0 < disc S T z → ∃ p q : ℚ, Shape S T p q z ∧ Tags p q z ∧ d₂ q = d₂ b := by
  let x := absc S T c
  obtain ⟨hk,hx,hxx,hxr,-,-⟩ := absc_tag h t
  change 9 ≤ S*T at hk
  change x < 0 at hx
  change (T*c-1)*x=4*T*(c-S) at hxx
  change 4*T*(a*b)= -c*x at hxr
  obtain ⟨ha,hb,hc,he,hn,-⟩ := t
  obtain ⟨hs,ht,-,htc⟩ := h.positive ha hb hc
  have hT : 1 < T := by nlinarith
  have hr := dpos hb.ne'
  let η := min (min (d₂ x) (d₂ (4-x)))
    ((min (d₂ c) (d₂ b))*(d₂ T)*(d₂ (4-x))/(d₂ (T*c-1)))
  have h1 := dpos ht.ne'
  have h2 : 0 < d₂ (T*c-1) := dpos (by linarith)
  have h3 := dpos hx.ne
  have h4' : 0 < d₂ (4-x) := dpos (by linarith)
  have h5 := dpos hc.ne'
  refine ⟨η,by unfold η;positivity,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro X Y HH hX heta
  let z := readZ S T X
  change 0 < disc S T z → _
  intro hD
  have hzd : 0 < T*(4-X) := mul_pos ht (by linarith)
  have hz : 0 < z := div_pos (by linarith) hzd
  have hzS : z < S := by
    apply (div_lt_iff₀ hzd).mpr
    linarith [mul_neg_of_pos_of_neg (show 0 < S*T-1 by linarith) hX]
  have hzx' : c-z=(T*c-1)*(x-X)/(T*(4-X)) := by
    unfold z readZ
    rw [eq_div_iff hzd.ne',sub_mul,div_mul_cancel₀ _ hzd.ne']
    linarith
  obtain ⟨p,q,hs',hpq,hi⟩ := cubic_back (p:=S-1) (q:=0) hT
    (show S*T=(1+(S-1+0))*T by ring) hX HH
  change p+q+z=1+(S-1+0) at hs'
  change 4*T*(p*q)= -z*X at hpq
  change (p+q)*z+p*q=T*z*(p*q) at hi
  have hpq' : 0 < p*q := pos_of_mul_pos_right (hpq.symm ▸
    mul_pos_of_neg_of_neg (neg_neg_of_pos hz) hX) (by positivity : 0 ≤ 4*T)
  have hp : 0 < p := by
    by_contra! he'
    linarith [mul_nonpos_of_nonpos_of_nonneg he' (show 0≤q by linarith)]
  have hq : 0 < q := pos_of_mul_pos_right hpq' hp.le
  have hsh : Shape S T p q z := ⟨by linarith,by field_simp;linarith⟩
  have hd : p ≠ q := by
    intro e
    have hd' := disc_pair hp hq hz hsh
    rw [e,sub_self] at hd'
    linarith [mul_pos (sub_pos.mpr hzS) hD]
  have hx2 : d₂ X = d₂ x := by
    exact same (by rw [←padicNorm.neg (p:=2) (X-x),neg_sub]
                   exact lt_of_lt_of_le heta ((min_le_left _ _).trans (min_le_left _ _)))
  have hx3 : d₂ (4-X)=d₂ (4-x) := by
    exact same (by rw [show 4-X-(4-x)=x-X by ring]
                   exact lt_of_lt_of_le heta ((min_le_left _ _).trans (min_le_right _ _)))
  have hzs : d₂ (c-z) < min (d₂ c) (d₂ b) := by
    rw [hzx',padicNorm.div,padicNorm.mul,padicNorm.mul,hx3,
      div_lt_iff₀ (by positivity),←mul_assoc,mul_comm (d₂ (T*c-1))]
    exact (lt_div_iff₀ h2).mp (lt_of_lt_of_le heta (min_le_right _ _))
  have hzn : d₂ z=d₂ c := by
    apply same
    rw [←padicNorm.neg (p:=2) (z-c),neg_sub]
    exact lt_of_lt_of_le hzs (min_le_left _ _)
  have hsum : d₂ (p+q) ≤ d₂ b := by
    rw [show p+q=a+b+(c-z) by linarith [h.hs]]
    exact le_trans padicNorm.nonarchimedean (max_le
      (le_trans padicNorm.nonarchimedean (by rw [he,max_self]))
      ((lt_of_lt_of_le hzs (min_le_right _ _)).le))
  have hprod : d₂ (p*q)=d₂ b*d₂ b := by
    have h₁ := congrArg (padicNorm 2) hpq
    have h₂ := congrArg (padicNorm 2) hxr
    rw [padicNorm.mul,padicNorm.mul _ X,padicNorm.neg,hzn,hx2] at h₁
    rw [padicNorm.mul,padicNorm.mul a b,he,padicNorm.mul _ x,padicNorm.neg] at h₂
    exact mul_left_cancel₀ (padicNorm.ne_zero (by positivity : 4*T ≠ 0)) (h₁.trans h₂.symm)
  have hpd := equal_pair hr hsum hprod
  have hqd := equal_pair hr (a:=q) (b:=p) (by rwa [add_comm]) (by rwa [mul_comm])
  exact ⟨p,q,hsh,⟨hp,hq,hz,hpd.trans hqd.symm,by rwa [hqd,hzn],hd⟩,hqd⟩

end ReciprocalSums.Diophantine.Dyadic
