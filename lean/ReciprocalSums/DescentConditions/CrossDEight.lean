import ReciprocalSums.DescentConditions.CrossDEdge

/-! All eight local classes have trivial first coordinate.  The valuation
bit is in the second coordinate, unlike the good reduction model. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver FiveTermTwo WeierstrassCurve
open ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
local notation "F" => ℚ_[2]
variable {m x y : F}

open ReciprocalSums.Diophantine.Cover

def price (i j k : Bool) : F := if i then 2*signed j k else signed j k

theorem price_ne (i j k : Bool) : price i j k ≠ 0 := by
  cases i
  · exact signed_ne _ _
  exact mul_ne_zero (by norm_num : (2:F)≠0) (signed_ne _ _)

private theorem signed_val (i j : Bool) : (signed i j).valuation = 0 := by
  have h := Padic.norm_eq_zpow_neg_valuation (signed_ne i j)
  rw [signed_norm] at h
  have he := (zpow_right_strictMono₀ (show (1:ℝ)<↑(2:ℕ) by norm_num)).injective
    (h.symm.trans (zpow_zero _).symm)
  omega

private theorem two_val : (2:F).valuation=1 := by
  simpa using (Padic.valuation_p (p:=2))

theorem price_val (i j k : Bool) :
    (price i j k).valuation = if i then (1:ℤ) else 0 := by
  cases i
  · exact signed_val _ _
  change (2*signed j k).valuation = 1
  rw [Padic.valuation_mul (by norm_num : (2:F)≠0) (signed_ne _ _),two_val,signed_val,add_zero]

theorem price_unique {i j k l r s : Bool}
    (h : IsSquare (price i j k / price l r s)) : i=l ∧ j=r ∧ k=s := by
  have he := Padic.valuation_mul (div_ne_zero (price_ne i j k) (price_ne l r s))
    (price_ne l r s)
  rw [div_mul_cancel₀ _ (price_ne l r s)] at he
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h
  rw [hz,Padic.valuation_pow,price_val,price_val] at he
  have hil : i=l := by
    push_cast at he
    cases i <;> cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at he <;> first | rfl | omega
  refine ⟨hil,signed_inj ?_⟩
  subst l
  cases i
  · exact h
  change IsSquare ((2*signed j k)/(2*signed r s)) at h
  rwa [mul_div_mul_left _ _ (by norm_num : (2:F)≠0)] at h

theorem priced (hx:x≠0) : ∃ i j k, IsSquare (x / price i j k) := by
  rcases Int.even_or_odd x.valuation with he|ho
  · obtain ⟨j,k,h⟩ := even_class hx he
    exact ⟨false,j,k,h⟩
  have ht : (2:F)≠0 := by norm_num
  have hn := div_ne_zero hx ht
  have he := Padic.valuation_mul hn ht
  rw [div_mul_cancel₀ _ ht,two_val] at he
  obtain ⟨a,ha⟩ := ho
  obtain ⟨j,k,h⟩ := even_class hn ⟨a,by omega⟩
  exact ⟨true,j,k,by change IsSquare (x/(2*signed j k)); rwa [←div_div]⟩

theorem Stiff.first (hm : Stiff m) (P : Points m) : IsSquare (pair P).1 := by
  cases P with
  | zero => exact IsSquare.one
  | some x y h =>
    by_cases hx : x=0
    · subst x
      obtain ⟨z,hz⟩ := square_close (x:=m)
        (by rw [norm_sub_rev];linarith [hm.small])
      simpa [pair,adjusted] using ((isSquare_iff_exists_sq _).mpr ⟨z,hz.symm⟩ : IsSquare m)
    simp only [pair_some,adjusted,if_neg hx]
    by_cases h₁ : ‖x-1‖<1/4
    · obtain ⟨z,hz⟩ := square_close h₁
      exact (isSquare_iff_exists_sq _).mpr ⟨z,hz.symm⟩
    have hp : 0 < ‖x-1‖ := by linarith
    have hn := norm_pos_iff.mp hp
    have hc : ‖(x-m)/(x-1)-1‖<1/4 := by
      rw [show (x-m)/(x-1)-1=(1-m)/(x-1) by field_simp; ring,
          norm_div,div_lt_iff₀ hp]
      linarith [hm.small]
    obtain ⟨z,hz⟩ := square_close hc
    have hr : IsSquare ((x-m)/(x-1)) := (isSquare_iff_exists_sq _).mpr ⟨z,hz.symm⟩
    have hx₁ : x-m ≠ 0 := by
      intro hz
      rw [hz,zero_div,zero_sub,norm_neg,norm_one] at hc
      norm_num at hc
    rw [show x=(y/(x-1))^2 / ((x-m)/(x-1)) by
          rw [div_pow,equation.mp h.1];field_simp <;> ring]
    exact (IsSquare.sq _).div hr

theorem Stiff.full (hm : Stiff m) (i j k : Bool) : Cover m 1 (price i j k) := by
  let b := price i j k
  let d : F := b*4^2
  have hb : 1/32 ≤ ‖d‖ ∧ ‖d‖ ≤ 1/16 := by
    unfold d b
    rw [norm_mul,norm_pow,norm_four]
    cases i
    · rw [show price false j k=signed j k from rfl,signed_norm]; norm_num
    rw [show price true j k=2*signed j k from rfl,norm_mul,norm_two,signed_norm]; norm_num
  have hd : 0 < ‖d‖ := by linarith
  have hd' := norm_pos_iff.mp hd
  obtain ⟨r,hr⟩ := square_close (x:=1+d) (by rw [add_sub_cancel_left];linarith)
  obtain ⟨v,hv⟩ := square_close (x:=1+(1-m)/d)
    (by rw [add_sub_cancel_left,norm_div,div_lt_iff₀ hd]; linarith [hm.small])
  refine ⟨r,4,4*v,1,by simp,?_,?_⟩
  · rw [hr]
    change 1*(1+b*4^2)-b*4^2=(1:F)^2
    ring
  rw [one_mul,one_mul,hr,mul_pow,hv]
  change 1+d-b*(4^2*(1+(1-m)/d))=m*1^2
  rw [← mul_assoc b,show b*4^2=d from rfl]
  field_simp
  <;> ring

private theorem compare_classes {a b c:F} (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (h:IsSquare (a/b)) (g:IsSquare (a/c)) : IsSquare (b/c) := by
  simpa only [show a/c/(a/b)=b/c by field_simp] using g.div h

theorem Stiff.eight (hs : Stiff m) : Nat.card (ModTwo m)=8 := by
  have hm := hs.left
  have hl := hs.right
  have h (z:Bool×Bool×Bool) : ∃ P:Points m, Represents P 1 (price z.1 z.2.1 z.2.2) :=
    (cover_point hm hl one_ne_zero (price_ne z.1 z.2.1 z.2.2)).mp (hs.full _ _ _)
  choose P hp using h
  let row (z:Bool×Bool×Bool) : ModTwo m := QuotientAddGroup.mk (P z)
  have hr (z:Bool×Bool×Bool) (Q:Points m) :
      row z=(Q:ModTwo m) ↔ Represents Q 1 (price z.1 z.2.1 z.2.2) := by
    obtain ⟨hz,hz'⟩ := pair_ne hm hl (P z)
    obtain ⟨hx,hy⟩ := pair_ne hm hl Q
    rw [show row z=(P z:ModTwo m) from rfl,mod_eq hm hl]
    exact ⟨fun hq => ⟨compare_classes hz hx one_ne_zero hq.1 (hp z).1,
      compare_classes hz' hy (price_ne _ _ _) hq.2 (hp z).2⟩,
      fun hq => ⟨compare_classes one_ne_zero hz hx
        (by simpa only [inv_div] using (hp z).1.inv)
        (by simpa only [inv_div] using hq.1.inv),
        compare_classes (price_ne _ _ _) hz' hy
        (by simpa only [inv_div] using (hp z).2.inv)
        (by simpa only [inv_div] using hq.2.inv)⟩⟩
  have hb : Function.Bijective row := by
    constructor
    · intro z w hw
      have H := (hr z (P w)).mp hw
      obtain ⟨_,hy⟩ := pair_ne hm hl (P w)
      have h₁ := price_unique (compare_classes hy (price_ne z.1 z.2.1 z.2.2)
        (price_ne w.1 w.2.1 w.2.2) H.2 (hp w).2)
      exact Prod.ext h₁.1 (Prod.ext h₁.2.1 h₁.2.2)
    intro x
    obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i,j,k,hh⟩ := priced (pair_ne hm hl Q).2
    exact ⟨(i,j,k),(hr _ Q).mpr ⟨by rw [div_one];exact hs.first Q,hh⟩⟩
  rw [←Nat.card_eq_of_bijective row hb, Nat.card_eq_fintype_card]
  decide
end ReciprocalSums.CrossDyad
