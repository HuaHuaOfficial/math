import DotsRankBridge

/-! Addition on the actual squareclass quotient of pairs that have points
over all completions.  The group law is derived from the local Legendre
point groups separately, without imposing a rational point. -/
namespace DotsCurve
open DotsCover
variable {k : Type*} [Field k] {m a b c d : k}

private theorem square_mult_coord {s t u : k} (hs : s≠0) (ht : t≠0)
    (ha : a≠0) (hc : c≠0)
    (h : IsSquare (s*t*u)) (h₁ : IsSquare (s/a)) (h₂ : IsSquare (t/c)) :
    IsSquare (u/(a*c)) := by
  have h₃ := h.div ((h₁.mul h₂).mul (IsSquare.mul_self (a*c)))
  rwa [show s*t*u / ((s/a*(t/c))*(a*c*(a*c)))=u/(a*c) by field_simp] at h₃

theorem represents_add [DecidableEq k] (hm : m≠0) (hl : m≠1) (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hd : d≠0) {P Q : Points m} (hP : Represents P a b) (hQ : Represents Q c d) :
    Represents (P+Q) (a*c) (b*d) := by
  have hp := pair_ne hm hl P
  have hq := pair_ne hm hl Q
  have hx := law hm hl P Q
  exact ⟨square_mult_coord hp.1 hq.1 ha hc hx.1 hP.1 hQ.1,
    square_mult_coord hp.2 hq.2 hb hd hx.2 hP.2 hQ.2⟩

theorem cover_product [CharZero k] (hm : m≠0) (hl : m≠1)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (h₁ : Cover m a b) (h₂ : Cover m c d) : Cover m (a*c) (b*d) := by
  classical
  obtain ⟨P,hP⟩ := (cover_point hm hl ha hb).mp h₁
  obtain ⟨Q,hQ⟩ := (cover_point hm hl hc hd).mp h₂
  exact (cover_point hm hl (mul_ne_zero ha hc) (mul_ne_zero hb hd)).mpr
    ⟨P+Q,represents_add hm hl ha hb hc hd hP hQ⟩

section Rational
variable {m a b c d : ℚ}

theorem every_product (hm : m≠0) (hl : m≠1)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (h₁ : Every m a b) (h₂ : Every m c d) : Every m (a*c) (b*d) := by
  have h (F : Type) [Field F] [CharZero F] :
      Cover (m:F) (a:F) (b:F) → Cover (m:F) (c:F) (d:F) →
        Cover (m:F) ((a*c:ℚ):F) ((b*d:ℚ):F) := by
    push_cast
    exact cover_product (by exact_mod_cast hm) (by exact_mod_cast hl)
      (by exact_mod_cast ha) (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd)
  exact ⟨h ℝ h₁.1 h₂.1,fun p _ => h ℚ_[p] (h₁.2 p) (h₂.2 p)⟩

def LocalClasses (m : ℚ) (_hm : m≠0) (_hl : m≠1) := Classes m

variable {hm : m≠0} {hl : m≠1}

def multiply (hm : m≠0) (hl : m≠1) (u v : PairRep m) : PairRep m :=
  ⟨(u.val.1*v.val.1,u.val.2*v.val.2),mul_ne_zero u.property.1 v.property.1,
      mul_ne_zero u.property.2.1 v.property.2.1,
      every_product hm hl u.property.1 u.property.2.1 v.property.1 v.property.2.1
        u.property.2.2 v.property.2.2⟩

def trivialPair (m : ℚ) : PairRep m := ⟨(1,1),one_ne_zero,one_ne_zero,Every.trivial m⟩

def loc (hm : m≠0) (hl : m≠1) (u : PairRep m) : LocalClasses m hm hl :=
  Quotient.mk (relation m) u

private theorem prod_square {a b c d : ℚ} (h : IsSquare (a/b)) (k : IsSquare (c/d)) :
    IsSquare ((a*c)/(b*d)) := by
  rw [← div_mul_div_comm]
  exact h.mul k

instance : Zero (LocalClasses m hm hl) := ⟨loc hm hl (trivialPair m)⟩
instance : Neg (LocalClasses m hm hl) := ⟨id⟩

instance : Add (LocalClasses m hm hl) where
  add := Quotient.map₂ (sa := relation m) (sb := relation m) (sc := relation m)
    (multiply hm hl) (by
      intro u u' h v v' k
      exact ⟨prod_square h.1 k.1,prod_square h.2 k.2⟩)

theorem loc_add (u v : PairRep m) :
    loc hm hl u + loc hm hl v = loc hm hl (multiply hm hl u v) := rfl

instance : AddCommGroup (LocalClasses m hm hl) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro u v w
    change loc hm hl (multiply hm hl (multiply hm hl u v) w) =
      loc hm hl (multiply hm hl u (multiply hm hl v w))
    congr 1
    exact Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))
  add_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v
    change loc hm hl (multiply hm hl u v) = loc hm hl (multiply hm hl v u)
    congr 1
    exact Subtype.ext (Prod.ext (mul_comm _ _) (mul_comm _ _))
  zero_add := by
    intro x
    refine Quotient.inductionOn x ?_
    intro u
    change loc hm hl (multiply hm hl (trivialPair m) u) = loc hm hl u
    congr 1
    exact Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  add_zero := by
    intro x
    refine Quotient.inductionOn x ?_
    intro u
    change loc hm hl (multiply hm hl u (trivialPair m)) = loc hm hl u
    congr 1
    exact Subtype.ext (Prod.ext (mul_one _) (mul_one _))
  neg_add_cancel := by
    intro x
    refine Quotient.inductionOn x ?_
    intro u
    change loc hm hl (multiply hm hl u u) = loc hm hl (trivialPair m)
    apply Quotient.sound
    change IsSquare (u.val.1*u.val.1/1) ∧ IsSquare (u.val.2*u.val.2/1)
    rw [div_one,div_one]
    exact ⟨IsSquare.mul_self _,IsSquare.mul_self _⟩

theorem local_exponent (x : LocalClasses m hm hl) : x+x=0 := neg_add_cancel x

noncomputable def descentHom (hm : m≠0) (hl : m≠1) :
    ModTwo m →+ LocalClasses m hm hl where
  toFun := descent hm hl
  map_zero' := by
    exact descent_mk hm hl 0
  map_add' := by
    intro u v
    obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨Q,rfl⟩ := QuotientAddGroup.mk_surjective v
    rw [← QuotientAddGroup.mk_add,descent_mk,descent_mk,descent_mk]
    change loc hm hl (rationalPair hm hl (P+Q)) =
      loc hm hl (multiply hm hl (rationalPair hm hl P) (rationalPair hm hl Q))
    apply Quotient.sound
    obtain ⟨ha,hb⟩ := pair_ne hm hl P
    obtain ⟨hc,hd⟩ := pair_ne hm hl Q
    exact represents_add hm hl ha hb hc hd (represents_self hm hl P) (represents_self hm hl Q)

theorem descentHom_injective (hm : m≠0) (hl : m≠1) :
    Function.Injective (descentHom hm hl) := descent_injective hm hl

theorem loc_in_range (u : PairRep m) :
    loc hm hl u ∈ (descentHom hm hl).range ↔ Cover m u.val.1 u.val.2 :=
  in_range_iff hm hl u

end Rational
end DotsCurve
#print axioms DotsCurve.represents_add
#print axioms DotsCurve.cover_product
#print axioms DotsCurve.every_product
#print axioms DotsCurve.local_exponent
#print axioms DotsCurve.descentHom
#print axioms DotsCurve.descentHom_injective
#print axioms DotsCurve.loc_in_range
