import DotsSample

/-!
# The actual dyadic Kummer quotient on this sample

Work on E(m), not its nonsplit 2-isogenous model.  The two square-class
coordinates of a point modulo doubles have representatives 1,5 and
1,−1,5,−5 respectively.  The argument uses v₂(1−m)=4 throughout.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace DotsCT.LocalTwo
open DotsCurve DotsCover FiveTermTwo
open scoped Classical

local notation "F" => ℚ_[2]

variable {m x y : F} {K : ℕ} {ε m₀ : ℚ}

theorem data (s:Sample K ε m₀) :
    (m₀:F)≠0 ∧ (m₀:F)≠1 ∧ (1-(m₀:F)).valuation=4 := by
  have hm : padicValRat 2 (1-m₀)=4 := by
    obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hc,rfl⟩ := s
    exact (h.input plan hy hc).f.two
  rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at hm
  exact ⟨Rat.cast_ne_zero.mpr s.gates.1.ne',by exact_mod_cast s.gates.2.1.ne,hm⟩

def pos (i:Bool) : F := if i then 5 else 1
def signed (i j:Bool) : F := if i then -pos j else pos j

theorem pos_norm (i:Bool) : ‖pos i‖=1 := by cases i <;> simp [pos,norm_five]

theorem signed_norm (i j:Bool) : ‖signed i j‖=1 := by
  cases i <;> simp [signed,pos_norm]

theorem pos_ne (i:Bool) : pos i≠0 := norm_ne_zero_iff.mp ((pos_norm i).trans_ne one_ne_zero)
theorem signed_ne (i j:Bool) : signed i j≠0 :=
  norm_ne_zero_iff.mp ((signed_norm i j).trans_ne one_ne_zero)

theorem close_of_square (hx:‖x‖=1) (hy:‖y‖=1) (h:IsSquare (x/y)) :
    ‖x-y‖<(1/4:ℝ) := by
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp h
  have hn := congrArg norm ha
  rw [norm_pow,norm_div,hx,hy,one_div,inv_one] at hn
  have hh := sq_unit_close (show ‖a‖=1 by nlinarith [norm_nonneg a])
  have ny := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  rw [←ha,show x/y-1=(x-y)/y by field_simp,norm_div,hy,div_one] at hh
  exact hh

theorem pos_inj {i j:Bool} (h:IsSquare (pos i/pos j)) : i=j := by
  have hz := close_of_square (pos_norm i) (pos_norm j) h
  have h₁ : ‖(5:F)-1‖=1/4 := by rw [show (5:F)-1=4 by norm_num,norm_four]
  have h₂ : ‖(1:F)-5‖=1/4 := (norm_sub_rev _ _).trans h₁
  cases i <;> cases j
  · rfl
  · exact ((ne_of_lt hz) h₂).elim
  · exact ((ne_of_lt hz) h₁).elim
  · rfl

private theorem signed_near (i j:Bool) :
    ‖signed i j - signed i false‖≤(1/4:ℝ) := by
  have h : ‖pos j - 1‖≤(1/4:ℝ) := by
    cases j
    · simp [pos]
    · change ‖(5:F)-1‖≤_
      rw [show (5:F)-1=4 by norm_num,norm_four]
  cases i
  · exact h
  · change ‖-pos j- -(1:F)‖≤_
    rwa [show -pos j- -(1:F)= -(pos j-1) by ring,norm_neg]

theorem signed_inj {i j k l:Bool} (h:IsSquare (signed i j/signed k l)) :
    i=k ∧ j=l := by
  have h₀ := (close_of_square (signed_norm i j) (signed_norm k l) h).le
  have step {x y z:F} (h:‖x-y‖≤(1/4:ℝ)) (g:‖y-z‖≤(1/4:ℝ)) :
      ‖x-z‖≤(1/4:ℝ) := by
    rw [←sub_add_sub_cancel x y z]
    exact (Padic.nonarchimedean _ _).trans (max_le h g)
  have h₁ : i=k := by
    have he := step (show ‖signed i false - signed i j‖≤(1/4:ℝ) by
      rw [norm_sub_rev]; exact signed_near i j) (step h₀ (signed_near k l))
    have hpos : ‖(1:F)- -1‖=1/2 := by rw [show (1:F)- -1=2 by ring,norm_two]
    have hneg : ‖(-1:F)-1‖=1/2 := (norm_sub_rev _ _).trans hpos
    cases i <;> cases k
    · rfl
    · change ‖(1:F)- -1‖≤_ at he
      rw [hpos] at he
      norm_num at he
    · change ‖(-1:F)-1‖≤_ at he
      rw [hneg] at he
      norm_num at he
    · rfl
  subst k
  exact ⟨rfl,pos_inj (by cases i <;> simpa [signed] using h)⟩

theorem near_class (hx:‖x-1‖≤(1/4:ℝ)) : ∃i, IsSquare (x/pos i) := by
  rcases lt_or_eq_of_le hx with hl | he
  · obtain ⟨a,ha⟩ := square_close hl
    refine ⟨false,(isSquare_iff_exists_sq _).mpr ⟨a,?_⟩⟩
    rw [ha]
    exact div_one _
  obtain ⟨a,ha⟩ := five_class he
  refine ⟨true,(isSquare_iff_exists_sq _).mpr ⟨a,?_⟩⟩
  change x/5=_
  rw [←ha]
  ring

theorem unit_class (hx:‖x‖=1) : ∃i j, IsSquare (x/signed i j) := by
  have aux {w:F} (h:‖w‖<(1/2:ℝ)) : ‖w‖≤(1/4:ℝ) := by
    have ha := norm_le_half (show ‖w/2‖<1 by rw [norm_div,norm_two];linarith)
    rw [norm_div,norm_two] at ha
    linarith
  rcases lt_or_eq_of_le (norm_le_half (unit_sub_one hx)) with hl|he
  · obtain ⟨i,hi⟩ := near_class (aux hl)
    exact ⟨false,i,hi⟩
  have hp := unit_add_one (show ‖(x-1)/2‖=1 by rw [norm_div,he,norm_two];norm_num)
  rw [show (x-1)/2+1= -(-x-1)/2 by ring,norm_div,norm_neg,norm_two] at hp
  obtain ⟨i,hi⟩ := near_class (aux (show ‖-x-1‖<(1/2:ℝ) by linarith))
  exact ⟨true,i,by change IsSquare (x / -pos i); rwa [div_neg,←neg_div]⟩

theorem even_class (hx:x≠0) (he:Even x.valuation) : ∃i j,IsSquare (x/signed i j) := by
  obtain ⟨u,hu,hr⟩ := unit_repr hx
  obtain ⟨i,j,hs⟩ := unit_class hu
  obtain ⟨v,hv⟩ := he
  rw [hv,zpow_add₀ (by norm_num : (2:F)≠0)] at hr
  refine ⟨i,j,?_⟩
  rw [hr,mul_div_right_comm]
  exact hs.mul (IsSquare.mul_self _)

theorem left_cover (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) (i:Bool) :
    Cover m (pos i) 1 := by
  cases i
  · exact DotsCover.unit
  obtain ⟨v,hv⟩ := D_v4_five (show 1-m+m=1 by ring) h4
  change Cover m 5 1
  refine (cover_iff_kummer (by norm_num) one_ne_zero hm hl).mpr
    (Or.inr (Or.inr (Or.inr ⟨5,v,by norm_num,by norm_num,hv,?_,?_⟩)))
  · rw [div_self (by norm_num : (5:F)≠0)]; exact IsSquare.one
  · exact (isSquare_iff_exists_sq _).mpr ⟨2,by norm_num⟩

theorem right_cover (h4:(1-m).valuation=4) (i j:Bool) : Cover m 1 (signed i j) := by
  apply B_to_cover_one (signed_ne i j)
  right
  obtain ⟨v,hv,-⟩ := B_v4_lift (show 1-m+m=1 by ring) h4
    (X:=signed i j * 4^2) (by rw [norm_mul,norm_pow,signed_norm,norm_four];norm_num)
  exact ⟨4,v,by norm_num,hv⟩

theorem reps (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) (P:Points m) :
    ∃ i j k, Represents P (pos i) (signed j k) := by
  obtain ⟨hx,hy⟩ := pair_ne hm hl P
  have h := (cover_point hm hl hx hy).mpr ⟨P,represents_self hm hl P⟩
  have hi : ∃i, IsSquare ((pair P).1/pos i) := by
    rcases (D_v4_iff (show 1-m+m=1 by ring) h4 hx).mp (cover_projects hx hy hm h) with
      ⟨v,hv⟩|⟨v,hv⟩
    · exact ⟨false,(isSquare_iff_exists_sq _).mpr ⟨v,by rw [hv];exact div_one _⟩⟩
    refine ⟨true,(isSquare_iff_exists_sq _).mpr ⟨v,?_⟩⟩
    change (pair P).1/5=_
    rw [←hv]
    ring
  obtain ⟨i,hi⟩ := hi
  have h' := cover_product hm hl hx hy (pos_ne i) one_ne_zero h (left_cover hm hl h4 i)
  rw [mul_one] at h'
  have hs : IsSquare ((pair P).1*pos i) := by
    simpa only [div_mul_cancel₀ _ (pos_ne i),←mul_assoc] using (hi.mul (IsSquare.mul_self (pos i)))
  have hB := rescale (mul_ne_zero hx (pos_ne i)) hy one_ne_zero hy
    (by rw [div_one]; exact hs) (by rw [div_self hy]; exact IsSquare.one) h'
  refine ⟨i,?_⟩
  rcases cover_one_to_B hy hl hB with hq|hr
  · exact ⟨false,false,by refine ⟨hi,?_⟩;change IsSquare ((pair P).2/1);rwa [div_one]⟩
  obtain ⟨j,k,hk⟩ := even_class hy ((B_v4_iff (show 1-m+m=1 by ring) h4 hy).mp hr)
  exact ⟨j,k,hi,hk⟩

private theorem compare_classes {a b c:F} (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (h:IsSquare (a/b)) (g:IsSquare (a/c)) : IsSquare (b/c) := by
  simpa only [show a/c/(a/b)=b/c by field_simp] using g.div h

theorem eight (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    Nat.card (ModTwo m)=8 := by
  have h (z:Bool×Bool×Bool) : ∃ P:Points m, Represents P (pos z.1) (signed z.2.1 z.2.2) := by
    apply (cover_point hm hl (pos_ne _) (signed_ne _ _)).mp
    simpa only [mul_one,one_mul] using cover_product hm hl (pos_ne z.1) one_ne_zero
      one_ne_zero (signed_ne z.2.1 z.2.2) (left_cover hm hl h4 z.1)
      (right_cover h4 z.2.1 z.2.2)
  choose P hp using h
  let row (z:Bool×Bool×Bool) : ModTwo m := QuotientAddGroup.mk (P z)
  have hr (z:Bool×Bool×Bool) (Q:Points m) :
      row z=(Q:ModTwo m) ↔ Represents Q (pos z.1) (signed z.2.1 z.2.2) := by
    obtain ⟨hz,hz'⟩ := pair_ne hm hl (P z)
    obtain ⟨hx,hy⟩ := pair_ne hm hl Q
    rw [show row z=(P z:ModTwo m) from rfl,mod_eq hm hl]
    exact ⟨fun hq => ⟨compare_classes hz hx (pos_ne _) hq.1 (hp z).1,
      compare_classes hz' hy (signed_ne _ _) hq.2 (hp z).2⟩,
      fun hq => ⟨compare_classes (pos_ne _) hz hx
        (by simpa only [inv_div] using (hp z).1.inv)
        (by simpa only [inv_div] using hq.1.inv),
        compare_classes (signed_ne _ _) hz' hy
        (by simpa only [inv_div] using (hp z).2.inv)
        (by simpa only [inv_div] using hq.2.inv)⟩⟩
  have hb : Function.Bijective row := by
    constructor
    · intro z w hw
      have H := (hr z (P w)).mp hw
      obtain ⟨hx,hy⟩ := pair_ne hm hl (P w)
      have h₁ := pos_inj (compare_classes hx (pos_ne _) (pos_ne _) H.1 (hp w).1)
      have h₂ := signed_inj (compare_classes hy (signed_ne _ _) (signed_ne _ _) H.2 (hp w).2)
      exact Prod.ext h₁ (Prod.ext h₂.1 h₂.2)
    intro x
    obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i,j,k,hh⟩ := reps hm hl h4 Q
    exact ⟨(i,j,k),(hr _ Q).mpr hh⟩
  rw [←Nat.card_eq_of_bijective row hb, Nat.card_eq_fintype_card]
  decide

theorem sample_eight (s:Sample K ε m₀) : Nat.card (ModTwo (m₀:F))=8 :=
  let h := data s
  eight h.1 h.2.1 h.2.2

end DotsCT.LocalTwo

#print axioms DotsCT.LocalTwo.even_class
#print axioms DotsCT.LocalTwo.reps
#print axioms DotsCT.LocalTwo.eight
#print axioms DotsCT.LocalTwo.sample_eight
end