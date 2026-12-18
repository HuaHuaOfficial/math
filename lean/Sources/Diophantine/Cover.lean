import Mathlib

/-!
Explicit split 2-coverings of v²=u(u−1)(u−m).
The object counted below is defined by equations over ℚ and its completions.
No finiteness, Hasse-principle or low-rank input is assumed in the definitions.
-/

namespace DotsCover
section Field
variable {k : Type*} [Field k] {m a b a' b' : k}

/-- Homogeneous diagonal intersection of two quadrics. The four variables
are projective coordinates; t=0 is retained. -/
def Cover (m a b : k) : Prop :=
  ∃ r s w t : k, ¬(r=0 ∧ s=0 ∧ w=0 ∧ t=0) ∧
    a*r^2-b*s^2=t^2 ∧ a*r^2-a*b*w^2=m*t^2

def B (m b : k) : Prop :=
  IsSquare b ∨ ∃ q y : k, q≠0 ∧ y^2=(b*q^2)*((b*q^2)^2+2*(1+m)*(b*q^2)+(1-m)^2)

def D (m a : k) : Prop :=
  ∃ q v : k, q≠0 ∧ v^2=(a*q^2)*(a*q^2-1)*(a*q^2-m)

theorem unit : Cover (m:k) 1 1 :=
  ⟨1,1,1,0,by simp,by ring,by ring⟩

theorem rescale (ha : a≠0) (hb : b≠0) (ha' : a'≠0) (hb' : b'≠0)
    (hs : IsSquare (a/a')) (ht : IsSquare (b/b')) (h : Cover m a b) :
    Cover m a' b' := by
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp ht
  have hu₀ : u≠0 := fun e => (div_ne_zero ha ha') (by rw [hu,e];ring)
  have hv₀ : v≠0 := fun e => (div_ne_zero hb hb') (by rw [hv,e];ring)
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  rw [(div_eq_iff ha').mp hu,(div_eq_iff hb').mp hv] at h₁ h₂
  refine ⟨u*r,v*s,u*v*w,t,?_,?_,?_⟩
  · simpa [hu₀,hv₀] using hn
  · linear_combination h₁
  · linear_combination h₂

/-- Translation by (0,0), on the space of coverings. -/
theorem shift_zero (ha : a≠0) (h : Cover m a b) : Cover m (m*a) (-b) := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  refine ⟨t,a*w,s,a*r,?_,?_,?_⟩
  · rintro ⟨h₃,h₄,h₅,h₆⟩
    exact hn ⟨(mul_eq_zero.mp h₆).resolve_left ha,h₅,(mul_eq_zero.mp h₄).resolve_left ha,h₃⟩
  · linear_combination -a*h₂
  · linear_combination -m*a*h₁

/-- Translation by (1,0), on the space of coverings. -/
theorem shift_one (hb : b≠0) (h : Cover m a b) : Cover m a ((1-m)*b) := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  refine ⟨b*w,t,r,b*s,?_,?_,?_⟩
  · rintro ⟨h₃,h₄,h₅,h₆⟩
    exact hn ⟨h₅,(mul_eq_zero.mp h₆).resolve_left hb,(mul_eq_zero.mp h₃).resolve_left hb,h₄⟩
  · linear_combination b*h₁-b*h₂
  · linear_combination m*b*h₁-b*h₂

theorem cover_projects (ha : a≠0) (hb : b≠0) (hm : m≠0)
    (h : Cover m a b) : D m a := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  by_cases ht : t=0
  · rw [ht] at h₁ h₂
    have hs : s≠0 := by
      intro e
      have hr : r=0 := by
        have he : a*r^2=0 := by simpa [e] using h₁
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left ha)
      have hw : a*b*w^2=0 := by simpa [hr] using h₂
      exact hn ⟨hr,e,sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left (mul_ne_zero ha hb)),ht⟩
    have he : a*w^2=s^2 := by
      apply mul_left_cancel₀ hb
      linear_combination h₁-h₂
    have hw : w≠0 := fun e => pow_ne_zero 2 hs (by rw [← he,e];ring)
    have hx : a*(w/s)^2=1 := by field_simp;exact he
    exact ⟨w/s,0,div_ne_zero hw hs,by rw [hx];ring⟩
  by_cases hr : r=0
  · rw [hr] at h₁ h₂
    have hs : s≠0 := fun e => pow_ne_zero 2 ht (by rw [← h₁,e];ring)
    have he : a*w^2=m*s^2 := by
      apply mul_left_cancel₀ hb
      linear_combination m*h₁-h₂
    have hw : w≠0 := fun e => mul_ne_zero hm (pow_ne_zero 2 hs) (by rw [← he,e];ring)
    have hx : a*(w/s)^2=m := by field_simp;linear_combination he
    exact ⟨w/s,0,div_ne_zero hw hs,by rw [hx];ring⟩
  refine ⟨r/t,a*b*r*s*w/t^3,div_ne_zero hr ht,?_⟩
  have e₁ : a*(r/t)^2-1=b*(s/t)^2 := by field_simp;linear_combination h₁
  have e₂ : a*(r/t)^2-m=a*b*(w/t)^2 := by field_simp;linear_combination h₂
  rw [e₁,e₂]
  ring

theorem cover_one_to_B (hb : b≠0) (hm : m≠1) (h : Cover m 1 b) : B m b := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  simp only [one_mul] at h₁ h₂
  by_cases ht : t=0
  · left
    rw [ht] at h₁ h₂
    have hs : s≠0 := by
      intro e
      have hr : r=0 := by
        have he : r^2=0 := by simpa [e] using h₁
        exact sq_eq_zero_iff.mp he
      have hw : b*w^2=0 := by simpa [hr] using h₂
      exact hn ⟨hr,e,sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left hb),ht⟩
    refine (isSquare_iff_exists_sq _).mpr ⟨r/s,?_⟩
    field_simp
    linear_combination -h₁
  right
  have hei : b*(w+s)*(w-s)=(1-m)*t^2 := by linear_combination h₁-h₂
  have hws : w+s≠0 := by
    intro e
    exact mul_ne_zero (sub_ne_zero.mpr hm.symm) (pow_ne_zero 2 ht) (by rw [← hei,e];ring)
  let q := (w+s)/t
  let x := b*q^2
  have he : x-(1-m)=2*b*q*(s/t) := by
    unfold x q
    field_simp
    linear_combination hei
  have h0 : b*(s/t)^2+1=(r/t)^2 := by field_simp;linear_combination -h₁
  have he' : x^2+2*(1+m)*x+(1-m)^2=4*x*(r/t)^2 := by
    rw [show x^2+2*(1+m)*x+(1-m)^2=(x-(1-m))^2+4*x by ring,he,← h0]
    unfold x
    ring
  refine ⟨q,2*x*(r/t),div_ne_zero hws ht,?_⟩
  change (2*x*(r/t))^2=x*(x^2+2*(1+m)*x+(1-m)^2)
  rw [he']
  ring

variable [CharZero k]

theorem B_to_cover_one (hb : b≠0) (h : B m b) : Cover m 1 b := by
  rcases h with hs|⟨q,y,hq,hy⟩
  · exact rescale one_ne_zero one_ne_zero one_ne_zero hb (by simp [IsSquare.one])
      (by simpa using hs.inv) unit
  let x := b*q^2
  have hx : x≠0 := mul_ne_zero hb (pow_ne_zero 2 hq)
  change y^2=x*(x^2+2*(1+m)*x+(1-m)^2) at hy
  let r := y/(2*x)
  let s := (x-(1-m))/(2*b*q)
  let w := (x+(1-m))/(2*b*q)
  refine ⟨r,s,w,1,by simp,?_,?_⟩
  · have he : r^2-1=(x-(1-m))^2/(4*x) := by
      unfold r
      field_simp
      rw [hy]
      ring
    rw [one_mul,sub_eq_iff_eq_add,show r^2= (x-(1-m))^2/(4*x)+1 by linear_combination he]
    unfold s x
    field_simp
    ring
  · have he : r^2-m=(x+(1-m))^2/(4*x) := by
      unfold r
      field_simp
      rw [hy]
      ring
    rw [one_mul,one_mul,sub_eq_iff_eq_add,show r^2= (x+(1-m))^2/(4*x)+m by linear_combination he]
    unfold w x
    field_simp
    ring

theorem one_iff (hb : b≠0) (hm : m≠1) : Cover m 1 b ↔ B m b :=
  ⟨cover_one_to_B hb hm,B_to_cover_one hb⟩

/-- Explicit pair coordinates of the split descent. The first three
alternatives are infinity, (0,0), (1,0); (m,0) is an ordinary pair here. -/
def Kummer (m a b : k) : Prop :=
  (IsSquare a ∧ IsSquare b) ∨
  (IsSquare (m/a) ∧ IsSquare ((-1)/b)) ∨
  (IsSquare a ∧ IsSquare ((1-m)/b)) ∨
  ∃ u v : k, u≠0 ∧ u≠1 ∧ v^2=u*(u-1)*(u-m) ∧ IsSquare (u/a) ∧ IsSquare ((u-1)/b)

theorem cover_iff_kummer (ha : a≠0) (hb : b≠0) (hm : m≠0) (hl : m≠1) :
    Cover m a b ↔ Kummer m a b := by
  constructor
  · rintro ⟨r,s,w,t,hn,h₁,h₂⟩
    by_cases ht : t=0
    · left
      rw [ht] at h₁ h₂
      have hw : w≠0 := by
        intro e
        have hr : r=0 := by
          have hi : a*r^2=0 := by simpa [e] using h₂
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left ha)
        have he : b*s^2=0 := by simpa [hr] using h₁
        exact hn ⟨hr,sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hb),e,ht⟩
      constructor
      · refine (isSquare_iff_exists_sq _).mpr ⟨s/w,?_⟩
        field_simp
        apply mul_left_cancel₀ hb
        linear_combination h₁-h₂
      · refine (isSquare_iff_exists_sq _).mpr ⟨r/w,?_⟩
        field_simp
        apply mul_left_cancel₀ ha
        linear_combination -h₂
    have e₁ : a*(r/t)^2-1=b*(s/t)^2 := by field_simp;linear_combination h₁
    have e₂ : a*(r/t)^2-m=a*b*(w/t)^2 := by field_simp;linear_combination h₂
    have e₃ : IsSquare ((a*(r/t)^2-1)/b) := by rw [e₁,mul_div_cancel_left₀ _ hb];exact .sq _
    by_cases hr : r=0
    · right;left
      rw [hr] at h₁ h₂
      have hs : s≠0 := fun e => pow_ne_zero 2 ht (by rw [← h₁,e];ring)
      refine ⟨(isSquare_iff_exists_sq _).mpr ⟨w/s,?_⟩,by simpa [hr] using e₃⟩
      field_simp
      apply mul_left_cancel₀ hb
      linear_combination h₂-m*h₁
    have e₄ : IsSquare (a*(r/t)^2/a) := by rw [mul_div_cancel_left₀ _ ha];exact .sq _
    by_cases hu : a*(r/t)^2=1
    · right;right;left
      rw [hu] at e₄ e₂
      refine ⟨by simpa using e₄.inv,(isSquare_iff_exists_sq _).mpr ⟨w/r,?_⟩⟩
      rw [e₂]
      have hx : a*r^2=t^2 := by field_simp at hu;exact hu
      field_simp
      linear_combination w^2*hx
    right;right;right
    refine ⟨a*(r/t)^2,a*b*r*s*w/t^3,mul_ne_zero ha (pow_ne_zero _ (div_ne_zero hr ht)),
      hu,?_,e₄,e₃⟩
    rw [e₁,e₂]
    ring
  · rintro (⟨hs,ht⟩|⟨hs,ht⟩|⟨hs,ht⟩|⟨u,v,hu,hu',hv,hs,ht⟩)
    · exact rescale one_ne_zero one_ne_zero ha hb (by simpa using hs.inv)
        (by simpa using ht.inv) unit
    · have e : Cover m m (-1) := by simpa using shift_zero one_ne_zero (unit (m:=m))
      exact rescale hm (neg_ne_zero.mpr one_ne_zero) ha hb hs ht e
    · have e : Cover m 1 (1-m) := by simpa using shift_one one_ne_zero (unit (m:=m))
      exact rescale one_ne_zero (sub_ne_zero.mpr hl.symm) ha hb (by simpa using hs.inv) ht e
    obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
    obtain ⟨s,hq⟩ := (isSquare_iff_exists_sq _).mp ht
    have hr' : r≠0 := fun e => div_ne_zero hu ha (by rw [hr,e];ring)
    have hs' : s≠0 := fun e => div_ne_zero (sub_ne_zero.mpr hu') hb (by rw [hq,e];ring)
    have eu : a*r^2=u := by rw [← hr];field_simp
    have ev : b*s^2=u-1 := by rw [← hq];field_simp
    refine ⟨r,s,v/(a*b*r*s),1,by simp,by rw [eu,ev];ring,?_⟩
    have ew : a*b*(v/(a*b*r*s))^2=u-m := by
      field_simp
      rw [hv,← eu,show a*r^2-1=b*s^2 by rw [eu,ev]]
      ring
    rw [eu,ew];ring

end Field

section Rational
variable {m a b a' b' : ℚ}

/-- One and the same rational pair works at the real place and at every
finite place. The projective coordinates may vary with the place. -/
def Every (m a b : ℚ) : Prop :=
  Cover (m:ℝ) (a:ℝ) (b:ℝ) ∧ ∀ (p : ℕ) [Fact p.Prime], Cover (m:ℚ_[p]) (a:ℚ_[p]) (b:ℚ_[p])

def AllD (m a : ℚ) : Prop :=
  D (m:ℝ) (a:ℝ) ∧ ∀ (p : ℕ) [Fact p.Prime], D (m:ℚ_[p]) (a:ℚ_[p])

def AllB (m b : ℚ) : Prop :=
  B (m:ℝ) (b:ℝ) ∧ ∀ (p : ℕ) [Fact p.Prime], B (m:ℚ_[p]) (b:ℚ_[p])

theorem Every.project (ha : a≠0) (hb : b≠0) (hm : m≠0) (h : Every m a b) :
    AllD m a :=
  ⟨cover_projects (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
    (Rat.cast_ne_zero.mpr hm) h.1,
   fun p _ => cover_projects (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
    (Rat.cast_ne_zero.mpr hm) (h.2 p)⟩

theorem Every.shift0 (ha : a≠0) (h : Every m a b) : Every m (m*a) (-b) := by
  constructor
  · rw [Rat.cast_mul,Rat.cast_neg]
    exact shift_zero (Rat.cast_ne_zero.mpr ha) h.1
  · intro p hp
    rw [Rat.cast_mul,Rat.cast_neg]
    exact shift_zero (Rat.cast_ne_zero.mpr ha) (h.2 p)

theorem Every.shift1 (hb : b≠0) (h : Every m a b) : Every m a ((1-m)*b) := by
  constructor
  · rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    exact shift_one (Rat.cast_ne_zero.mpr hb) h.1
  · intro p hp
    rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    exact shift_one (Rat.cast_ne_zero.mpr hb) (h.2 p)

theorem every_one_iff (hb : b≠0) (hm : m≠1) : Every m 1 b ↔ AllB m b := by
  have cast_ne {k : Type} [Field k] [CharZero k] : (m:k)≠1 := by exact_mod_cast hm
  constructor
  · rintro ⟨h,d⟩
    refine ⟨?_,fun p hp => ?_⟩
    · rw [Rat.cast_one] at h
      exact cover_one_to_B (Rat.cast_ne_zero.mpr hb) cast_ne h
    · have h' := d p
      rw [Rat.cast_one] at h'
      exact cover_one_to_B (Rat.cast_ne_zero.mpr hb) cast_ne h'
  · rintro ⟨h,d⟩
    refine ⟨?_,fun p hp => ?_⟩
    · rw [Rat.cast_one]
      exact B_to_cover_one (Rat.cast_ne_zero.mpr hb) h
    · rw [Rat.cast_one]
      exact B_to_cover_one (Rat.cast_ne_zero.mpr hb) (d p)

private theorem cast_sq_div {k : Type*} [Field k] [CharZero k] (h : IsSquare (a/b)) :
    IsSquare ((a:k)/(b:k)) := by
  rw [← Rat.cast_div]
  exact IsSquare.map (Rat.castHom k) h

theorem Every.scale (ha : a≠0) (hb : b≠0) (ha' : a'≠0) (hb' : b'≠0)
    (hu : IsSquare (a/a')) (hv : IsSquare (b/b')) (h : Every m a b) :
    Every m a' b' :=
  ⟨rescale (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
    (Rat.cast_ne_zero.mpr ha') (Rat.cast_ne_zero.mpr hb') (cast_sq_div hu) (cast_sq_div hv) h.1,
   fun p _ => rescale (Rat.cast_ne_zero.mpr ha) (Rat.cast_ne_zero.mpr hb)
    (Rat.cast_ne_zero.mpr ha') (Rat.cast_ne_zero.mpr hb') (cast_sq_div hu) (cast_sq_div hv) (h.2 p)⟩

theorem Every.square (ha : a≠0) (hb : b≠0) (hm : m≠1)
    (hs : IsSquare a) (h : Every m a b) : AllB m b := by
  apply (every_one_iff hb hm).mp
  exact h.scale ha hb one_ne_zero hb (by simpa using hs) (by rw [div_self hb];exact IsSquare.one)

theorem Every.other (ha : a≠0) (hb : b≠0) (hm : m≠1) (hm' : m≠0)
    (hs : IsSquare (a/m)) (h : Every m a b) : AllB m (-b) := by
  have hs' : IsSquare (m*a) := by
    rw [show m*a=m^2*(a/m) by field_simp]
    exact (IsSquare.sq _).mul hs
  exact (h.shift0 ha).square (mul_ne_zero hm' ha) (neg_ne_zero.mpr hb) hm hs'

theorem Every.trivial (m : ℚ) : Every m 1 1 := by
  constructor
  · rw [Rat.cast_one];exact unit
  · intro p hp;rw [Rat.cast_one];exact unit

def PairRep (m : ℚ) := {z : ℚ × ℚ // z.1≠0 ∧ z.2≠0 ∧ Every m z.1 z.2}

private theorem sq_trans {u v w : ℚ} (hv : v≠0)
    (hu : IsSquare (u/v)) (hw : IsSquare (v/w)) : IsSquare (u/w) := by
  rw [show u/w=u/v*(v/w) by field_simp]
  exact hu.mul hw

def relation (m : ℚ) : Setoid (PairRep m) where
  r x y := IsSquare (x.val.1/y.val.1) ∧ IsSquare (x.val.2/y.val.2)
  iseqv := by
    constructor
    · intro x
      rw [div_self x.property.1,div_self x.property.2.1]
      exact ⟨IsSquare.one,IsSquare.one⟩
    · rintro x y ⟨h₁,h₂⟩
      exact ⟨by simpa using h₁.inv,by simpa using h₂.inv⟩
    · rintro x y z ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
      exact ⟨sq_trans y.property.1 h₁ h₃,sq_trans y.property.2.1 h₂ h₄⟩

def Classes (m : ℚ) := Quotient (relation m)

def SmallD (m : ℚ) : Prop :=
  ∀ a : ℚ, a≠0 → AllD m a → IsSquare a ∨ IsSquare (a/m)

def SmallB (m : ℚ) : Prop :=
  ∃ f : ℚ → Bool × Bool, ∀ b c : ℚ, b≠0 → c≠0 → AllB m b → AllB m c →
    f b=f c → IsSquare (b/c)

theorem class_upper (hm : m≠0) (hm' : m≠1) (hd : SmallD m) (hb : SmallB m) :
    Finite (Classes m) ∧ Nat.card (Classes m)≤8 := by
  classical
  obtain ⟨f,hf⟩ := hb
  let color : PairRep m → Bool × Bool × Bool := fun z =>
    if IsSquare z.val.1 then (true,f z.val.2) else (false,f (-z.val.2))
  have he (x y : PairRep m) (hc : color x=color y) : (relation m).r x y := by
    obtain ⟨ha,hb,hxy⟩ := x.property
    obtain ⟨hc',hd',huv⟩ := y.property
    unfold color at hc
    change IsSquare (x.val.1/y.val.1) ∧ IsSquare (x.val.2/y.val.2)
    by_cases h₁ : IsSquare x.val.1
    · rw [ite_eq_left h₁] at hc
      by_cases h₂ : IsSquare y.val.1
      · rw [ite_eq_left h₂] at hc
        exact ⟨h₁.div h₂,hf _ _ hb hd' (hxy.square ha hb hm' h₁)
          (huv.square hc' hd' hm' h₂) (congrArg Prod.snd hc)⟩
      · simp [h₂] at hc
    · rw [ite_eq_right h₁] at hc
      by_cases h₂ : IsSquare y.val.1
      · simp [h₂] at hc
      rw [ite_eq_right h₂] at hc
      have h₁' := (hd _ ha (hxy.project ha hb hm)).resolve_left h₁
      have h₂' := (hd _ hc' (huv.project hc' hd' hm)).resolve_left h₂
      have hh := hf _ _ (neg_ne_zero.mpr hb) (neg_ne_zero.mpr hd')
        (hxy.other ha hb hm' hm h₁') (huv.other hc' hd' hm' hm h₂') (congrArg Prod.snd hc)
      exact ⟨sq_trans hm h₁' (by simpa using h₂'.inv),by simpa using hh⟩
  let enc : Classes m → Bool × Bool × Bool := fun z => color (Quotient.out z)
  have hi : Function.Injective enc := by
    intro x y h
    have hh := Quotient.sound (he (Quotient.out x) (Quotient.out y) h)
    exact (Quotient.out_eq x).symm.trans (hh.trans (Quotient.out_eq y))
  exact ⟨Finite.of_injective enc hi,(Nat.card_le_card_of_injective enc hi).trans
    (by simp [Nat.card_eq_fintype_card])⟩

theorem negative_of_cover (hb : b<0) (hm : m≠1) (h : Cover m 1 b) :
    ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) := by
  rcases cover_one_to_B hb.ne hm h with hs|⟨q,y,hq,hy⟩
  · exact ((not_lt.mpr hs.nonneg) hb).elim
  exact ⟨b*q^2,y,mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero hq),hy⟩

private def bit (a : ℚ) (i : Bool) : ℚ := if i then a else 1

private theorem bit_ne (ha : a≠0) (i : Bool) : bit a i≠0 := by
  cases i <;> simp [bit,ha]

private theorem bit_pos (ha : 0<a) (i : Bool) : 0<bit a i := by
  cases i <;> simp [bit,ha]

private theorem bit_inj {i j : Bool} (ha : ¬IsSquare a)
    (h : IsSquare (bit a i/bit a j)) : i=j := by
  cases i <;> cases j
  · rfl
  · exact (ha (by simpa [bit] using h.inv)).elim
  · exact (ha (by simpa [bit] using h)).elim
  · rfl

private theorem bit_pair_inj {i j u v : Bool} (ha : 0<a) (hb : b<0)
    (hs : ¬IsSquare a)
    (h : IsSquare ((bit a i*bit b j)/(bit a u*bit b v))) : (i,j)=(u,v) := by
  have hj : j=v := by
    have ht := h.nonneg
    cases j <;> cases v
    · rfl
    · exact ((not_lt.mpr ht) (div_neg_of_pos_of_neg (by simpa [bit] using bit_pos ha i)
        (mul_neg_of_pos_of_neg (bit_pos ha u) hb))).elim
    · exact ((not_lt.mpr ht) (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (bit_pos ha i) hb)
        (by simpa [bit] using bit_pos ha u))).elim
    · rfl
  subst v
  rw [mul_div_mul_right _ _ (bit_ne hb.ne j)] at h
  rw [bit_inj hs h]


private def Eight (m b : ℚ) (i : Bool × Bool × Bool) : ℚ × ℚ :=
  (bit m i.1,bit (-1) i.1*(bit (1-m) i.2.1*bit b i.2.2))

private theorem Eight_inj (hm : ¬IsSquare m) (hl : ¬IsSquare (1-m)) (hl' : 0<1-m)
    (hb : b<0) (i j : Bool × Bool × Bool) (h₁ : IsSquare ((Eight m b i).1/(Eight m b j).1))
    (h₂ : IsSquare ((Eight m b i).2/(Eight m b j).2)) : i=j := by
  obtain ⟨i₁,i₂,i₃⟩ := i
  obtain ⟨j₁,j₂,j₃⟩ := j
  have eq : i₁=j₁ := bit_inj hm h₁
  subst j₁
  change IsSquare ((bit (-1) i₁ * (bit (1-m) i₂*bit b i₃)) /
    (bit (-1) i₁ * (bit (1-m) j₂*bit b j₃))) at h₂
  rw [mul_div_mul_left _ _ (bit_ne (by norm_num) i₁)] at h₂
  exact congrArg (Prod.mk i₁) (bit_pair_inj hl' hb hl h₂)

private theorem Eight_every (hm : m≠0) (hl : m≠1) (hb : b<0) (h : AllB m b)
    (i : Bool × Bool × Bool) : (Eight m b i).1≠0 ∧ (Eight m b i).2≠0 ∧
    Every m (Eight m b i).1 (Eight m b i).2 := by
  have hq : Every m 1 (bit b i.2.2) := by
    unfold bit
    split
    · exact (every_one_iff hb.ne hl).mpr h
    · exact Every.trivial _
  have hr : Every m 1 (bit (1-m) i.2.1 * bit b i.2.2) := by
    unfold bit at *
    split
    · exact hq.shift1 (bit_ne hb.ne _)
    · simpa using hq
  refine ⟨bit_ne hm _,mul_ne_zero (bit_ne (by norm_num) _)
    (mul_ne_zero (bit_ne (sub_ne_zero.mpr hl.symm) _) (bit_ne hb.ne _)),?_⟩
  unfold Eight
  dsimp only
  cases hi : i.1
  · simpa [bit] using hr
  · simpa only [show bit m true=m from rfl,show bit (-1) true=(-1:ℚ) from rfl,
      neg_one_mul,mul_one] using hr.shift0 one_ne_zero

theorem class_exact (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (hd : SmallD m) (hb : SmallB m) (hneg : b<0) (h : AllB m b) :
    Finite (Classes m) ∧ Nat.card (Classes m)=8 := by
  obtain ⟨hf,hu⟩ := class_upper hm hl.ne hd hb
  let _ := hf
  let f : Bool × Bool × Bool → Classes m := fun i =>
    Quotient.mk (relation m) ⟨Eight m b i,Eight_every hm hl.ne hneg h i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh := @Quotient.exact (PairRep m) (relation m)
      ⟨Eight m b i,Eight_every hm hl.ne hneg h i⟩
      ⟨Eight m b j,Eight_every hm hl.ne hneg h j⟩ hij
    exact Eight_inj hms hls (sub_pos.mpr hl) hneg i j hh.1 hh.2
  exact ⟨hf,le_antisymm hu ((show 8 ≤ Nat.card (Bool × Bool × Bool) by
    simp [Nat.card_eq_fintype_card]).trans (Nat.card_le_card_of_injective f hi))⟩


theorem Cover.cast (h : Cover m a b) {k : Type*} [Field k] [CharZero k] :
    Cover (m:k) (a:k) (b:k) := by
  obtain ⟨r,s,w,t,hn,h₁,h₂⟩ := h
  exact ⟨r,s,w,t,by simpa using hn,by exact_mod_cast h₁,by exact_mod_cast h₂⟩

theorem Every.of_cover (h : Cover m a b) : Every m a b := ⟨h.cast,fun _ _ => h.cast⟩

private theorem Eight_of_cover (hb : b≠0) (h : Cover m 1 b)
    (i : Bool × Bool × Bool) : Cover m (Eight m b i).1 (Eight m b i).2 := by
  have hq : Cover m 1 (bit b i.2.2) := by
    unfold bit
    split
    · exact h
    · exact unit
  have hr : Cover m 1 (bit (1-m) i.2.1 * bit b i.2.2) := by
    unfold bit at *
    split
    · exact shift_one (bit_ne hb _) hq
    · simpa using hq
  unfold Eight
  dsimp only
  cases hi : i.1
  · simpa [bit] using hr
  · simpa only [show bit m true=m from rfl,show bit (-1) true=(-1:ℚ) from rfl,
      neg_one_mul,mul_one] using shift_zero one_ne_zero hr

/-- A negative rational point forces rational solubility of *every*
locally soluble pair once the explicit eight-class bound is known.
No converse to a local-global theorem is being smuggled in. -/
theorem all_of_negative (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (hsize : Finite (Classes m) ∧ Nat.card (Classes m)≤8)
    (hpoint : ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)) :
    ∀ a c : ℚ, a≠0 → c≠0 → Every m a c → Cover m a c := by
  obtain ⟨b,y,hneg,hy⟩ := hpoint
  have hx : Cover m 1 b := B_to_cover_one hneg.ne
    (Or.inr ⟨1,y,one_ne_zero,by simpa using hy⟩)
  have h : AllB m b := (every_one_iff hneg.ne hl.ne).mp (Every.of_cover hx)
  let _ := hsize.1
  let f : Bool × Bool × Bool → Classes m := fun i =>
    Quotient.mk (relation m) ⟨Eight m b i,Eight_every hm hl.ne hneg h i⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh := @Quotient.exact (PairRep m) (relation m)
      ⟨Eight m b i,Eight_every hm hl.ne hneg h i⟩
      ⟨Eight m b j,Eight_every hm hl.ne hneg h j⟩ hij
    exact Eight_inj hms hls (sub_pos.mpr hl) hneg i j hh.1 hh.2
  have surj := (hi.bijective_of_nat_card_le (hsize.2.trans
    (show 8≤Nat.card (Bool × Bool × Bool) by simp [Nat.card_eq_fintype_card]))).2
  intro a c ha hc hac
  obtain ⟨i,hi⟩ := surj (Quotient.mk (relation m) ⟨(a,c),ha,hc,hac⟩)
  have hh := @Quotient.exact (PairRep m) (relation m)
    ⟨Eight m b i,Eight_every hm hl.ne hneg h i⟩ ⟨(a,c),ha,hc,hac⟩ hi
  have he := Eight_every hm hl.ne hneg h i
  exact rescale he.1 he.2.1 ha hc hh.1 hh.2 (Eight_of_cover hneg.ne hx i)

/-- The exact outstanding global implication, not a claim that it is true. -/
theorem all_iff_negative (hm : m≠0) (hl : m<1)
    (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (hsize : Finite (Classes m) ∧ Nat.card (Classes m)≤8)
    (hneg : b<0) (h : AllB m b) :
    (∀ a c : ℚ, a≠0 → c≠0 → Every m a c → Cover m a c) ↔
    ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) :=
  ⟨fun hg => negative_of_cover hneg hl.ne
    (hg _ _ one_ne_zero hneg.ne ((every_one_iff hneg.ne hl.ne).mpr h)),
   all_of_negative hm hl hms hls hsize⟩

end Rational

end DotsCover
#print axioms DotsCover.rescale
#print axioms DotsCover.shift_zero
#print axioms DotsCover.shift_one
#print axioms DotsCover.cover_projects
#print axioms DotsCover.one_iff
#print axioms DotsCover.class_upper

#print axioms DotsCover.cover_iff_kummer
#print axioms DotsCover.negative_of_cover
#print axioms DotsCover.class_exact
#print axioms DotsCover.all_iff_negative
