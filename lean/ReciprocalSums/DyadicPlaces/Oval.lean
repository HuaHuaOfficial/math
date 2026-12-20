import ReciprocalSums.DyadicPlaces.Press
import ReciprocalSums.DyadicPlaces.Step
import Mathlib.Topology.Order.Compact

/-! The complete real negative oval is attained in closure while
staying in one fixed dyadic neighborhood of the initial abscissa. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
open Set

variable {A B x y η : ℚ}

def oval (A B x η : ℚ) : Set (ℝ × ℝ) :=
  {p | ∃ u v : ℚ, On A B u v ∧ u<0 ∧ d₂ (x-u) < η ∧ p=((u:ℝ),(v:ℝ))}

lemma oval_closed {p : ℝ × ℝ} (hp : p ∈ closure (oval A B x η)) :
    p.2^2=p.1^3+(A:ℝ)*p.1^2+(B:ℝ)*p.1 ∧ p.1≤0 ∧ p.1^2+(A:ℝ)*p.1+B ≤ 0 := by
  let C := {q : ℝ × ℝ | q.2^2=q.1^3+(A:ℝ)*q.1^2+(B:ℝ)*q.1 ∧ q.1≤0 ∧
    q.1^2+(A:ℝ)*q.1+B ≤ 0}
  have hc : IsClosed C :=
    (isClosed_eq (f:=fun q : ℝ × ℝ => q.2^2)
      (g:=fun q => q.1^3+(A:ℝ)*q.1^2+(B:ℝ)*q.1) (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (f:=fun q : ℝ × ℝ => q.1) (g:=fun _ => 0) (by fun_prop) continuous_const).inter
       (isClosed_le (f:=fun q : ℝ × ℝ => q.1^2+(A:ℝ)*q.1+B) (g:=fun _ => 0)
          (by fun_prop) continuous_const))
  have hs : oval A B x η ⊆ C := by
    rintro _ ⟨u,v,hv,hu,_,rfl⟩
    have h : u^2 + A*u+B ≤ 0 := by
      unfold On at hv
      by_contra! h
      linarith [mul_neg_of_neg_of_pos hu h,sq_nonneg v]
    unfold On at hv
    exact ⟨by dsimp;exact_mod_cast hv,by dsimp;exact_mod_cast hu.le,by dsimp;exact_mod_cast h⟩
  exact closure_minimal hs hc hp

lemma oval_negative (ha : 0≤A) (hb : 1≤B)
    {p : ℝ × ℝ} (hp : p ∈ closure (oval A B x η)) : -(A:ℝ) ≤ p.1 ∧ p.1 < 0 := by
  obtain ⟨-,h,h'⟩ := oval_closed hp
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have h₀ : 0 ≤ (A:ℝ) := by exact_mod_cast ha
  constructor
  · by_contra! hn
    linarith [mul_nonneg_of_nonpos_of_nonpos h (show p.1+A≤0 by linarith)]
  · exact lt_of_le_of_ne h (by intro he;rw [he] at h';linarith)

lemma oval_compact (ha : 0≤A) (hb : 1≤B) (x η : ℚ) :
    IsCompact (closure (oval A B x η)) := by
  let M := 1+(A:ℝ)^3
  have hc := (isCompact_Icc (a:=-(A:ℝ)) (b:=0)).prod (isCompact_Icc (a:=-M) (b:=M))
  refine hc.of_isClosed_subset isClosed_closure ?_
  intro p hp
  obtain ⟨h₁,h₂⟩ := oval_negative ha hb hp
  refine ⟨⟨h₁,h₂.le⟩,?_⟩
  have h₃ := (oval_closed hp).1
  have ha' : 0 ≤ (A:ℝ) := by exact_mod_cast ha
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast hb
  have h₄ : p.1^2 ≤ (A:ℝ)^2 := sq_le_sq' h₁ (by linarith)
  have h₅ : p.2^2 ≤ (A:ℝ)^3 := by
    linarith [mul_le_mul_of_nonneg_left h₄ ha',
      mul_nonpos_of_nonpos_of_nonneg h₂.le (sq_nonneg p.1),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (B:ℝ) by linarith) h₂.le]
  change -M ≤ p.2 ∧ p.2 ≤ M
  unfold M
  constructor <;> linarith [sq_nonneg (p.2+1),sq_nonneg (p.2-1),
    pow_nonneg ha' 3]

theorem oval_reach (ha : 0≤A) (hb : 1≤B) (h : On A B x y) (hx : x < 0)
    (big : ∀ M : ℚ, 0 < M → ∃ X Y, On A B X Y ∧ M < X ∧ M < d₂ X)
    (hη : 0 < η) (hη' : η ≤ d₂ x) {t : ℝ} (ht : t^2+(A:ℝ)*t+B≤0) :
    ∃ z : ℝ, (t,z) ∈ closure (oval A B x η) := by
  let O := oval A B x η
  have h0 : ((x:ℝ),(y:ℝ)) ∈ O := ⟨x,y,h,hx,by rw [sub_self,padicNorm.zero];exact hη,rfl⟩
  obtain ⟨p,hp,hm⟩ := (oval_compact ha hb x η).exists_isMinOn
    ⟨_,subset_closure h0⟩ (show Continuous fun u : ℝ × ℝ => (u.1-t)^2 by fun_prop).continuousOn
  suffices e : p.1=t by exact ⟨p.2,by rwa [←e,Prod.mk.eta]⟩
  by_contra hn
  have hxp := (oval_negative ha hb hp).2
  obtain ⟨K,hK⟩ := improve (by exact_mod_cast ha) (by exact_mod_cast hb)
    hxp (oval_closed hp).1 ht hn
  obtain ⟨L,hL,hstep⟩ := uniform_step A B (d₂ x) η hη
  obtain ⟨n,hn'⟩ := exists_nat_gt K
  obtain ⟨X,Y,hxy,hX,hX'⟩ := big (max L n) (lt_of_lt_of_le hL (le_max_left _ _))
  have hX₀ : 0 < X := hL.trans ((max_lt_iff.mp hX).1)
  have hKX : K < (X:ℝ) := hn'.trans (by exact_mod_cast (max_lt_iff.mp hX).2)
  unfold On at hxy
  obtain ⟨Z,hZ,hD⟩ := hK X Y hKX (by exact_mod_cast hxy)
  obtain ⟨W,hW,hZ'⟩ : ∃ W : ℚ, On A B X W ∧ Z=W := by
    rcases hZ with e|e
    · exact ⟨Y,hxy,e⟩
    · exact ⟨-Y,by unfold On;rw [neg_sq,hxy],by simpa using e⟩
  let C := {q : ℝ × ℝ | (p.1-t)^2*((X:ℝ)-q.1)^4 ≤
    ((q.1-t)*((X:ℝ)-q.1)^2+diff A B q.1 q.2 X Z)^2}
  have hc : IsClosed C := by
    unfold C diff
    exact isClosed_le (by fun_prop) (by fun_prop)
  apply hD.not_ge
  refine closure_minimal (s:=O) ?_ hc hp
  rintro _ ⟨u,v,hv,hu,hd,rfl⟩
  have dr : d₂ u = d₂ x := by
    apply same
    rw [← padicNorm.neg (p:=2) (u-x),neg_sub]
    exact hd.trans_le hη'
  obtain ⟨a,b,hb',he,hh,hprod⟩ := hstep u v X W hv hW dr hη' (max_lt_iff.mp hX').1
  have hd' : d₂ (x-a) < η := by
    rw [show x-a=(x-u)+(u-a) by ring]
    exact dsum hd he
  have hnz : a ≠ 0 := by intro e;rw [e,sub_zero] at hd';exact hη'.not_gt hd'
  have hna : a < 0 := by
    by_contra! hp'
    have hh' := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hu hX₀)
      (sq_pos_of_pos (show 0 < X-u by linarith))
    linarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hp' hnz.symm) hh',sq_nonneg (u*W-X*v)]
  have ha' : ((a:ℝ),(b:ℝ)) ∈ O := ⟨a,b,hb',hna,hd',rfl⟩
  have hma : (p.1-t)^2 ≤ ((a:ℝ)-t)^2 := hm (subset_closure ha')
  have hh' : ((a:ℝ)-u)*((X:ℝ)-u)^2=diff A B u v X Z := by
    unfold diff
    rw [hZ']
    exact_mod_cast hh
  change (p.1-t)^2*((X:ℝ)-u)^4 ≤
    (((u:ℝ)-t)*((X:ℝ)-u)^2+diff A B u v X Z)^2
  rw [←hh',show ((u:ℝ)-t)*((X:ℝ)-u)^2+((a:ℝ)-u)*((X:ℝ)-u)^2=
      ((a:ℝ)-t)*((X:ℝ)-u)^2 by ring,mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right hma (by positivity)

end ReciprocalSums.Diophantine.Dyadic
