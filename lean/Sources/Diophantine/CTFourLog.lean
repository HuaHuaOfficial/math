import DotsCTLocalTorsion
import ReceiverTubeLog

/-!
# A dyadic logarithm on the exact sample and all Q₂-rational points

After doubling once, the two square-class coordinates force a gap in
the possible radii.  The tangent formula therefore puts [4]E(Q₂) in a
single ball on which the doubling-limit logarithm is an isometry at
zero.  In particular one has a *uniform* denominator bound and an
exact kernel, independently of a basis, modular map, or CM point.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsCT.LocalTwo
open DotsCurve DotsCurve.Center.Receiver FiveTermTwo WeierstrassCurve Filter
open scoped Classical Topology
local notation "F" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])
variable {m x y:F} {K:ℕ} {ε d:ℚ}

def tangent (m x y:F) := (E m).addX x x ((E m).slope x x y y)

theorem tangent_norm (hy:y≠0) (he:y^2=x*(x-1)*(x-m)) :
    ‖tangent m x y-1‖*(‖x‖*‖x-1‖*‖x-m‖)=4*‖(x-1)^2-(1-m)‖^2 := by
  have hn : y≠(E m).negY x y := by
    rw [neg_y]
    exact fun h=>hy (by linear_combination h/2)
  let l := (E m).slope x x y y
  have hs : l*(2*y)=3*x^2+2*(-(1+m))*x+m := by
    rw [show 2*y=y-(E m).negY x y by rw [neg_y];ring]
    unfold l
    rw [Affine.slope_of_Y_ne rfl hn,div_mul_cancel₀ _ (sub_ne_zero.mpr hn)]
    change 3*x^2+2*(-(1+m))*x+m-0*y=_
    ring
  have h : (tangent m x y-1)*(2*y)^2=((x-1)^2-(1-m))^2 := by
    change (l^2+0*l-(-(1+m))-x-x-1)*(2*y)^2=_
    rw [show (l^2+0*l-(-(1+m))-x-x-1)*(2*y)^2=
      (l*(2*y))^2 + 4*(m-2*x)*y^2 by ring,hs,he]
    ring
  rw [mul_pow,he] at h
  have hh := congrArg norm h
  simp only [norm_mul,norm_pow,norm_two] at hh
  linarith

theorem gap (hm:m≠0) (hl:m≠1) (hx:x≠1) (h:(E m).Nonsingular x y)
    (hd:(.some x y h:Points m)∈doubled m) :
    1≤‖x-1‖ ∨ ‖x-1‖≤1/16 := by
  by_cases hr : ‖x-1‖<1
  · right
    obtain ⟨hs,ht⟩ := (doubled_iff hm hl _).mp hd
    have hj := norm_one_close hr
    have hz := norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero)
    have hs' : IsSquare (x/1) := by simpa [pair,adjusted,hz] using hs
    have hb := close_of_square hj norm_one hs'
    have ht' : IsSquare (x-1) := by simpa [pair,adjusted,sub_ne_zero.mpr hx] using ht
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp ht'
    rw [hr,norm_pow] at hb ⊢
    have ha : ‖r/2‖<1 := by
      rw [norm_div,norm_two]
      nlinarith [norm_nonneg r]
    have hh := norm_le_half ha
    rw [norm_div,norm_two] at hh
    nlinarith [norm_nonneg r]
  exact Or.inl (le_of_not_gt hr)

theorem tangent_far (h4:(1-m).valuation=4) (hy:y≠0) (he:y^2=x*(x-1)*(x-m))
    (hb:1≤‖x-1‖ ∨ ‖x-1‖≤1/16) : 4≤‖tangent m x y-1‖ := by
  have h1 := norm_v4 h4
  have hp : 0<‖x‖*‖x-1‖*‖x-m‖ := by
    rw [←norm_mul,←norm_mul,←he,norm_pow]
    exact pow_pos (norm_pos_iff.mpr hy) _
  apply le_of_mul_le_mul_right _ hp
  rw [tangent_norm hy he]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have ha : ‖x-m‖≤ max ‖x-1‖ ‖1-m‖ := by
    have h := Padic.nonarchimedean (x-1) (1-m)
    rw [show x-1+(1-m)=x-m by ring] at h
    exact h
  rcases hb with hb|hb
  · have hc : ‖(x-1)^2-(1-m)‖=‖(x-1)^2‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow]
      nlinarith only [h1,hb]
    have hX : ‖x‖≤‖x-1‖ := by
      have h := Padic.nonarchimedean (x-1) (1:F)
      rw [sub_add_cancel,norm_one,max_eq_left hb] at h
      exact h
    have hM : ‖x-m‖≤‖x-1‖ := ha.trans (max_le le_rfl (by linarith))
    rw [hc,norm_pow]
    calc
      _ ≤ ‖x-1‖*‖x-1‖*‖x-1‖ := mul_le_mul (mul_le_mul_of_nonneg_right hX (norm_nonneg _)) hM (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ ‖x-1‖*‖x-1‖*‖x-1‖*‖x-1‖ := le_mul_of_one_le_right (by positivity) hb
      _ = _ := by ring
  have hc : ‖(x-1)^2-(1-m)‖=‖1-m‖ := by
    rw [norm_sub_rev]
    apply Padic.norm_eq_of_norm_sub_lt_right
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow]
    nlinarith only [h1,hb,norm_nonneg (x-1)]
  rw [hc,h1,norm_one_close (show ‖x-1‖<1 by linarith),one_mul,sq]
  exact mul_le_mul hb (ha.trans (max_le hb h1.le)) (norm_nonneg _) (by norm_num)

def Far : Points m → Prop
  | .zero => True
  | .some X _ _ => 4≤‖X-1‖

theorem double_far (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (P:Points m) (hp:P∈doubled m) : Far (P+P) := by
  cases P with
  | zero => change Far ((0:Points m)+0);rw [zero_add];trivial
  | some x y h =>
    by_cases hy : y=0
    · rw [Affine.Point.add_self_of_Y_eq (by rw [neg_y,hy,neg_zero])]
      trivial
    have hn : y≠(E m).negY x y := by
      rw [neg_y]
      exact fun e=>hy (by linear_combination e/2)
    have he := equation.mp h.1
    have hx : x≠1 := by
      intro hx
      exact pow_ne_zero 2 hy (by rw [he,hx];ring)
    rw [Affine.Point.add_self_of_Y_ne hn]
    exact tangent_far h4 hy he (gap hm hl hx h hp)

theorem four_far (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (P:Points m) : Far ((4:ℕ) • P) := by
  rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul,two_smul]
  exact double_far hm hl h4 (P+P) ((mem_doubled _).mpr ⟨P,rfl⟩)

theorem jnorm (x:F) : ‖j₂ x‖=‖x‖ := PadicComplex.norm_extends' 2 x

def liftC (m:F) : Points m →+ Points (j₂ m) := AstraSelmer.pointHom j₂ rfl

def qspot : Points m → F
  | .zero => 0
  | .some X Y _ => -(X-1)/(Y-(X-1))

theorem at_spot (P:Points m) : j₂ (qspot P)=Tube.spot (liftC m P) := by
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    change j₂ (-(x-1)/(y-(x-1)))= -(j₂ x-1)/(j₂ y-(j₂ x-1))
    rw [map_div₀,map_neg,map_sub,map_sub,map_sub,map_one]

theorem far_small (h4:(1-m).valuation=4) {P:Points m} (hP:Far P) :
    Tube.ball (1/2) (liftC m P) ∧ (qspot P=0 ↔ P=0) := by
  cases P with
  | zero => exact ⟨Tube.zero_in (by norm_num),iff_of_true rfl rfl⟩
  | some x y h =>
    change 4≤‖x-1‖ at hP
    have hX : ‖x‖=‖x-1‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show x-(x-1)=1 by ring,norm_one];linarith
    have hM : ‖x-m‖=‖x-1‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show x-m-(x-1)=1-m by ring,norm_v4 h4];linarith
    have he := congrArg norm (equation.mp h.1)
    rw [norm_pow,norm_mul,norm_mul,hX,hM] at he
    have hl : 2*‖x-1‖≤‖y‖ := by
      nlinarith only [hP,he,mul_le_mul_of_nonneg_right hP (sq_nonneg ‖x-1‖),norm_nonneg y]
    have hv : ‖y-(x-1)‖=‖y‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [sub_right_comm,sub_self,zero_sub,norm_neg];linarith
    have hx : x-1≠0 := norm_ne_zero_iff.mp (by linarith)
    have ht : y-(x-1)≠0 := norm_ne_zero_iff.mp (by linarith)
    refine ⟨⟨?_,?_⟩,iff_of_false (div_ne_zero (neg_ne_zero.mpr hx) ht) (by intro h;cases h)⟩
    · change (j₂ y-(j₂ x-1)≠0 ∧ ‖(-1:C)/(j₂ y-(j₂ x-1))‖≤1)
      rw [show j₂ y-(j₂ x-1)=j₂ (y-(x-1)) by rw [map_sub,map_sub,map_one],
        norm_div,norm_neg,norm_one,jnorm,hv]
      exact ⟨(map_ne_zero j₂).mpr ht,by rw [div_le_iff₀ (by linarith)];linarith⟩
    rw [←at_spot,jnorm,qspot,norm_div,norm_neg,hv,
      div_le_iff₀ (by linarith)]
    linarith

def IsQLog (L:Points m →+ F) : Prop :=
  ∀ P:Points m, Tendsto (fun n:ℕ=>qspot ((2:ℕ)^n • ((4:ℕ) • P))/(2:F)^n)
    atTop (𝓝 (4*L P)) ∧ ‖4*L P-qspot ((4:ℕ) • P)‖≤‖qspot ((4:ℕ) • P)‖^2

theorem qlog (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4) :
    ∃ L:Points m →+ F, IsQLog L ∧
      ∀ G:Points (j₂ m) →+ C, (∀ P, Tube.ball 1 P →
        Tendsto (Tube.sectionAt P) atTop (𝓝 (G P))) →
        ∀ P, j₂ (L P)=G (liftC m P) := by
  have hc : ‖1-j₂ m‖≤1/4 := by
    rw [show 1-j₂ m=j₂ (1-m) by simp,jnorm,norm_v4 h4]
    norm_num
  have hi : Isometry j₂ := by
    refine isometry_iff_dist_eq.mpr (fun x y=>?_)
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact jnorm (x-y)
  obtain ⟨G,hG⟩ := Tube.extend hc
  have small (P:Points m) : Tube.ball 1 (liftC m ((4:ℕ) • P)) := by
    obtain ⟨⟨h,h'⟩,_⟩ := far_small h4 (four_far hm hl h4 P)
    exact ⟨h,h'.trans (by norm_num)⟩
  let A (P:Points m) (n:ℕ) := qspot ((2:ℕ)^n • ((4:ℕ) • P))/(2:F)^n
  have hA (P:Points m) :
      j₂ ∘ A P=Tube.sectionAt (liftC m ((4:ℕ) • P)) := by
    funext n
    change j₂ (_/(2:F)^n)=Tube.spot _ / (2:C)^n
    rw [map_div₀,at_spot,map_pow,map_ofNat,map_nsmul]
  have hq (P:Points m) : ∃ a:F, j₂ a=G (liftC m P) := by
    have hx : G (liftC m ((4:ℕ) • P))∈Set.range j₂ := by
      refine hi.isClosedEmbedding.isClosed_range.mem_of_tendsto (hG _ (small P)).1 ?_
      rw [←hA]
      exact Eventually.of_forall (fun n=>⟨A P n,rfl⟩)
    obtain ⟨a,ha⟩ := hx
    rw [map_nsmul,map_nsmul,nsmul_eq_mul, Nat.cast_ofNat] at ha
    exact ⟨a/4,by rw [map_div₀,ha,map_ofNat,mul_div_cancel_left₀ _ (by norm_num)]⟩
  choose f hf using hq
  let L : Points m →+ F :=
    { toFun := f
      map_zero' := hi.injective (by rw [hf,map_zero,map_zero,map_zero])
      map_add' := fun P Q=>hi.injective (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  have hx (P:Points m) : j₂ (4*L P)=G (liftC m ((4:ℕ) • P)) := by
    change j₂ (4*f P)=_
    rw [map_mul,map_ofNat,hf,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
  refine ⟨L,?_,?_⟩
  · intro P
    obtain ⟨ht,hn⟩ := hG _ (small P)
    constructor
    · change Tendsto (A P) atTop (𝓝 (4*L P))
      rwa [hi.isEmbedding.tendsto_nhds_iff,hA,hx]
    rw [←jnorm (4*L P-qspot _),map_sub,hx,at_spot,
        ←jnorm (qspot _),at_spot]
    exact hn
  intro W hW P
  have he := tendsto_nhds_unique (hG _ (small P)).1 (hW _ (small P))
  rw [map_nsmul,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at he
  exact (hf P).trans (mul_left_cancel₀ (by norm_num : (4:C)≠0) he)

theorem IsQLog.norm (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    {L:Points m →+ F} (hL:IsQLog L) (P:Points m) :
    ‖L P‖=4*‖qspot ((4:ℕ) • P)‖ ∧ ‖L P‖≤2 ∧ (L P=0 ↔ (4:ℕ) • P=0) := by
  obtain ⟨⟨_,hp⟩,he⟩ := far_small h4 (four_far hm hl h4 P)
  rw [←at_spot,jnorm] at hp
  have ha : ‖4*L P‖=‖qspot ((4:ℕ) • P)‖ := by
    by_cases hz : qspot ((4:ℕ) • P)=0
    · have hh := (hL P).2
      rw [hz,sub_zero,norm_zero] at hh
      rw [hz,norm_zero]
      exact le_antisymm (by linarith) (norm_nonneg _)
    apply Padic.norm_eq_of_norm_sub_lt_right
    nlinarith [(hL P).2,norm_pos_iff.mpr hz]
  rw [norm_mul,norm_four] at ha
  refine ⟨by linarith,by linarith,?_⟩
  rw [←he]
  constructor
  · intro h
    rw [h,norm_zero] at ha
    exact norm_eq_zero.mp (by linarith)
  intro h
  rw [h,norm_zero] at ha
  exact norm_eq_zero.mp (by linarith)

theorem sample_qlog (s:Sample K ε d) :
    ∃ L:Points (d:F) →+ F, IsQLog L ∧ ∀ P, ‖L P‖≤2 ∧ (L P=0 ↔ (4:ℕ) • P=0) := by
  obtain ⟨hm,hl,h4⟩ := data s
  obtain ⟨L,hL,_⟩ := qlog hm hl h4
  exact ⟨L,hL,fun P=>(hL.norm hm hl h4 P).2⟩

end DotsCT.LocalTwo
#print axioms DotsCT.LocalTwo.tangent_norm
#print axioms DotsCT.LocalTwo.four_far
#print axioms DotsCT.LocalTwo.far_small
#print axioms DotsCT.LocalTwo.qlog
#print axioms DotsCT.LocalTwo.IsQLog.norm
#print axioms DotsCT.LocalTwo.sample_qlog
end