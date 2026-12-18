import DotsWeilFull

/- Red 209 / DotsWeilNode: static source joined before first elaboration. -/
/-! Local nodal coordinates. No split according to a chosen norm mesh:
the ultrametric triangle law alone determines the two preimage radii. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open IsUltrametricDist
open scoped Classical
variable {L:Type} [NormedField L] [IsUltrametricDist L] {l x z:L}

def node (l x:L) := x*(x-1)*(x-l)
def doubles (l x z:L) : Prop := (x^2-l)^2=4*z*node l x

theorem sub_max (x y:L) : ‖x-y‖ ≤ max ‖x‖ ‖y‖:=by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_le_max x (-y)

theorem gap {x y:L} (h:‖y‖<‖x‖) : ‖x-y‖=‖x‖:=by
  apply le_antisymm ((sub_max _ _).trans (max_le le_rfl h.le))
  have he:=norm_add_le_max (x-y) y
  rw [sub_add_cancel,le_max_iff] at he
  exact he.resolve_right (not_le.mpr h)

theorem gap' {x y:L} (h:‖x‖<‖y‖) : ‖x-y‖=‖y‖:=
  (norm_sub_rev _ _).trans (gap h)

theorem sub_one {x:L} (hx:‖x‖<1) : ‖x-1‖=1:=by
  rw [gap' (by rw [norm_one];exact hx : ‖x‖<‖(1:L)‖),norm_one]

theorem doubles.norm_eq (h:doubles l x z) (h₄:‖(4:L)‖=1) :
    ‖x^2-l‖^2=‖z‖*‖x‖*‖x-1‖*‖x-l‖:=by
  unfold doubles at h
  rw [←norm_pow,h,node,norm_mul,norm_mul,norm_mul,norm_mul,h₄]
  ring

theorem doubles.bounds (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (h₀:0<‖l‖) (hl:‖l‖<1) (hz:‖z‖≤1) : ‖l‖≤‖x‖ ∧ ‖x‖≤1:=by
  have he:=h.norm_eq h₄
  constructor
  · by_contra! hxl
    have hx:‖x‖<1:=hxl.trans hl
    have hsq:‖x^2‖<‖l‖:=by
      rw [norm_pow,sq]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx.le).trans_lt hxl
    rw [gap' hsq,sub_one hx,gap' hxl,mul_one,sq] at he
    exact (lt_irrefl ‖l‖) ((mul_left_cancel₀ h₀.ne' (by
      rw [mul_comm ‖l‖ (‖z‖*‖x‖)];exact he : ‖l‖*‖l‖=‖l‖*(‖z‖*‖x‖))).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hxl))
  · by_contra! hx
    have hxl:=hl.trans hx
    have hsq:‖l‖<‖x^2‖:=by
      rw [norm_pow,sq]
      exact hxl.trans_le (le_mul_of_one_le_left (norm_nonneg _) hx.le)
    rw [gap hsq,gap (by rw [norm_one];exact hx : ‖(1:L)‖<‖x‖),gap hxl,norm_pow] at he
    have hv:0<‖x‖:=h₀.trans hxl
    have hr:‖x‖*‖x‖^3=‖z‖*‖x‖^3:=by
      calc
        _ = (‖x‖^2)^2 :=by ring
        _ = _ :=he.trans (by ring)
    exact hx.not_ge ((mul_right_cancel₀ (pow_pos hv 3).ne' hr).trans_le hz)

theorem doubles.left_end (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (h₀:0<‖l‖) (hl:‖l‖<1) (hz:‖z‖≤1) (hx:‖x‖=‖l‖) :
    ‖z‖=1:=by
  have hsq:‖x^2‖<‖l‖:=by
    rw [norm_pow,hx,sq];exact mul_lt_of_lt_one_right h₀ hl
  have he:=h.norm_eq h₄
  rw [gap' hsq,sub_one (hx.trans_lt hl),hx,mul_one,sq] at he
  have he':‖l‖=‖z‖*‖x-l‖:=by
    apply mul_left_cancel₀ h₀.ne'
    rw [←mul_assoc,mul_comm ‖l‖ ‖z‖]
    exact he
  have hv:=sub_max x l
  rw [hx,max_self] at hv
  apply le_antisymm hz
  by_contra! hh
  exact (ne_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    (mul_lt_of_lt_one_left h₀ hh))) he'.symm

theorem doubles.right_end (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (hl:‖l‖<1) (hz:‖z‖≤1) (hx:‖x‖=1) :
    ‖z‖=1 ∧ ‖x-1‖=1:=by
  have hsq:‖l‖<‖x^2‖:=by rw [norm_pow,hx,one_pow];exact hl
  have he:=h.norm_eq h₄
  rw [gap hsq,gap (hl.trans_eq hx.symm),norm_pow,hx,one_pow,one_pow,mul_one,mul_one] at he
  have hv:=sub_max x 1
  rw [hx,norm_one,max_self] at hv
  exact ⟨le_antisymm hz (he.trans_le (mul_le_of_le_one_right (norm_nonneg _) hv)),
    le_antisymm hv (he.trans_le (mul_le_of_le_one_left (norm_nonneg _) hz))⟩

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.doubles.bounds
#print axioms DotsWeil.FixedOdd.Node.doubles.left_end
#print axioms DotsWeil.FixedOdd.Node.doubles.right_end
end

/- Red 210 / DotsWeilAnnulus: static source joined before first elaboration. -/
/-! Duplication at a nodal special fibre distinguishes the unit branch
from the annular branch. In the open annulus each inverse image has
one of the two exact complementary half radii. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open IsUltrametricDist
open scoped Classical
variable {L:Type} [NormedField L] [IsUltrametricDist L] {l x z:L}

theorem doubles.annulus (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (h₀:0<‖l‖) (hl:‖l‖<1) (hz:‖z‖<1) : ‖l‖<‖x‖ ∧ ‖x‖<1:=by
  obtain ⟨h₁,h₂⟩:=h.bounds h₄ h₀ hl hz.le
  exact ⟨h₁.lt_of_ne (fun h₃=>hz.ne (h.left_end h₄ h₀ hl hz.le h₃.symm)),
    h₂.lt_of_ne (fun h₃=>hz.ne (h.right_end h₄ hl hz.le h₃).1)⟩

theorem doubles.preunit (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (h₀:0<‖l‖) (hl:‖l‖<1) (hz:‖z‖=1) : ‖x‖=1 ∨ ‖x‖=‖l‖:=by
  obtain ⟨h₁,h₂⟩:=h.bounds h₄ h₀ hl hz.le
  by_contra! hn
  have hxl:‖l‖<‖x‖:=h₁.lt_of_ne hn.2.symm
  have hx:‖x‖<1:=h₂.lt_of_ne hn.1
  have hxx:‖x^2‖<‖x‖:=by
    rw [norm_pow,sq]
    exact mul_lt_of_lt_one_right (h₀.trans hxl) hx
  have he:=h.norm_eq h₄
  rw [hz,one_mul,sub_one hx,mul_one,gap hxl,←sq] at he
  have hh:= (sub_max (x^2) l).trans_lt (max_lt hxx hxl)
  exact hh.ne ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (by decide : (2:ℕ)≠0)).mp he)

theorem doubles.halve (h:doubles l x z) (h₄:‖(4:L)‖=1)
    (h₀:0<‖l‖) (hz₀:‖l‖<‖z‖) (hz:‖z‖<1) :
    ‖x‖^2=‖z‖ ∨ ‖x‖^2*‖z‖=‖l‖^2:=by
  obtain ⟨hxl,hx⟩:=h.annulus h₄ h₀ (hz₀.trans hz) hz
  have he:=h.norm_eq h₄
  rw [sub_one hx,mul_one,gap hxl,mul_assoc,←sq] at he
  rcases lt_trichotomy ‖x^2‖ ‖l‖ with hh|hh|hh
  · right
    rw [gap' hh] at he
    exact (mul_comm _ _).trans he.symm
  · exfalso
    have hb:=sub_max (x^2) l
    rw [hh,max_self] at hb
    rw [norm_pow] at hh
    rw [hh] at he
    have h₁:=pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [he,sq] at h₁
    exact hz₀.not_ge (le_of_mul_le_mul_right h₁ h₀)
  · left
    rw [gap hh,norm_pow,sq (‖x‖^2)] at he
    exact mul_right_cancel₀ (pow_pos (h₀.trans hxl) 2).ne' he

theorem doubles.origin (h:doubles l x 0) : x^2=l:=by
  unfold doubles at h
  rw [mul_zero,zero_mul,sq_eq_zero_iff,sub_eq_zero] at h
  exact h

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.doubles.annulus
#print axioms DotsWeil.FixedOdd.Node.doubles.preunit
#print axioms DotsWeil.FixedOdd.Node.doubles.halve
#print axioms DotsWeil.FixedOdd.Node.doubles.origin
end

/- Red 211 / DotsWeilHeight: static source joined before first elaboration. -/
/-! Exact height of a ramified transverse dyadic tower. The numerator
of its valuation stays odd; no choice of a half affects the conclusion. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsWeil.FixedOdd.Node
open IsUltrametricDist
open scoped Classical
variable {L:Type} [NormedField L] [IsUltrametricDist L] {l x z:L}


theorem doubles.height (h₀:0<‖l‖) (hl:‖l‖<1) (h₄:‖(4:L)‖=1)
    (y:ℕ→L) (h₁:y 0=0) (h:∀j:ℕ,doubles l (y (j+1)) (y j)) (n:ℕ) :
    ‖l‖<‖y (n+1)‖ ∧ ‖y (n+1)‖<1 ∧
      ∃k:ℕ,Odd k ∧ ‖y (n+1)‖^(2^(n+1):ℕ)=‖l‖^k:=by
  induction n with
  | zero =>
    have hw:=h 0
    rw [h₁] at hw
    obtain ⟨hu,hv⟩:=hw.annulus h₄ h₀ hl (by simp)
    refine ⟨hu,hv,1,odd_one,?_⟩
    simpa only [zero_add,pow_one,norm_pow] using congrArg norm hw.origin
  | succ n ih =>
    obtain ⟨hv,hw,k,hk,he⟩:=ih
    have hd:=h (n+1)
    obtain ⟨hu,hv'⟩:=hd.annulus h₄ h₀ hl hw
    refine ⟨hu,hv',?_⟩
    rcases hd.halve h₄ h₀ hv hw with hh|hh
    · refine ⟨k,hk,?_⟩
      rw [pow_succ' (2:ℕ) (n+1),pow_mul,hh,he]
    have hkle:k<2^(n+1):=by
      apply (pow_lt_pow_iff_right_of_lt_one₀ h₀ hl).mp
      rw [←he]
      exact pow_lt_pow_left₀ hv h₀.le (by positivity)
    have hkp:k≤2*2^(n+1):=by omega
    refine ⟨2*2^(n+1)-k,?_,?_⟩
    · obtain ⟨j,hj⟩:=hk
      exact ⟨2^(n+1)-j-1,by omega⟩
    apply mul_right_cancel₀ (pow_pos h₀ k).ne'
    rw [←pow_add,Nat.sub_add_cancel hkp,←he,pow_succ' (2:ℕ) (n+1),
      pow_mul,←mul_pow,hh,pow_mul]

theorem doubles.exact_half (h₀:0<‖l‖) (hl:‖l‖<1) (h₄:‖(4:L)‖=1)
    (y:ℕ→L) (h₁:y 0=0) (h:∀j:ℕ,doubles l (y (j+1)) (y j))
    {n k:ℕ} (hk:Odd k) {P:ℝ} (hp:0<P) (hv:‖l‖=P^(2^n*k:ℕ)) :
    ∃j:ℕ,Odd j ∧ ‖y (n+1)‖^2=P^j:=by
  obtain ⟨_,_,w,hw,he⟩:=doubles.height h₀ hl h₄ y h₁ h n
  refine ⟨k*w,hk.mul hw,?_⟩
  apply (pow_left_inj₀ (by positivity) (by positivity) (by positivity : (2:ℕ)^n≠0)).mp
  rw [←pow_mul,←pow_succ',he,hv,←pow_mul,←pow_mul]
  congr 1
  ring

end DotsWeil.FixedOdd.Node
#print axioms DotsWeil.FixedOdd.Node.doubles.height
#print axioms DotsWeil.FixedOdd.Node.doubles.exact_half
end
