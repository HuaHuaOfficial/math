import ReceiverLevels

/-! Actual complex level pairs modulo simultaneous nonzero scalar.
No value of a modular parametrization is needed for class invariance. -/

noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical nonZeroDivisors

abbrev Pair := AddSubgroup ℂ × AddSubgroup ℂ

def scale {A : Type} [CommRing A] (u : A) (L : AddSubgroup A) : AddSubgroup A :=
  L.map (AddMonoidHom.mulLeft u)

@[simp] theorem scale_one (L : AddSubgroup ℂ) : scale 1 L = L := by
  ext x; simp [scale]

theorem scale_mul (u v : ℂ) (L : AddSubgroup ℂ) :
    scale u (scale v L) = scale (u*v) L := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,mul_assoc u v z⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨v*z,⟨z,hz,rfl⟩,(mul_assoc u v z).symm⟩

def orbit : Setoid Pair where
  r P Q := ∃ u : ℂ, u ≠ 0 ∧ scale u P.1 = Q.1 ∧ scale u P.2 = Q.2
  iseqv := by
    refine ⟨fun P => ⟨1,one_ne_zero,scale_one _,scale_one _⟩,?_,?_⟩
    · rintro P Q ⟨u,hu,h₁,h₂⟩
      exact ⟨u⁻¹,inv_ne_zero hu,by rw [← h₁,scale_mul,inv_mul_cancel₀ hu,scale_one],
        by rw [← h₂,scale_mul,inv_mul_cancel₀ hu,scale_one]⟩
    rintro P Q R ⟨u,hu,h₁,h₂⟩ ⟨v,hv,h₃,h₄⟩
    exact ⟨v*u,mul_ne_zero hv hu,by rw [← scale_mul,h₁,h₃],by rw [← scale_mul,h₂,h₄]⟩

abbrev PairClass := Quotient orbit

variable {A : Type} [CommRing A] {p N q : ℕ} {f : Form p N}
variable (πN : A →+* ZMod N) (o : Oriented A f)

def point (L : AddSubgroup A) : PairClass :=
  Quotient.mk orbit ((level πN L).map o.i.toAddMonoidHom,L.map o.i.toAddMonoidHom)

theorem scale_image (a : A) (L : AddSubgroup A) :
    scale (o.i a) (L.map o.i.toAddMonoidHom) = (scale a L).map o.i.toAddMonoidHom := by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨a*z,⟨z,hz,rfl⟩,map_mul o.i a z⟩
  rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨o.i z,⟨z,hz,rfl⟩,(map_mul o.i a z).symm⟩

theorem scale_ideal (a : A) (I : Ideal A) :
    scale a I.toAddSubgroup = (Ideal.span {a} * I).toAddSubgroup := by
  ext z; exact Ideal.mem_span_singleton_mul.symm

theorem level_ideal {I : Ideal A} (h : Clean I N) :
    level πN I.toAddSubgroup = (I * RingHom.ker πN).toAddSubgroup := by
  rw [h.ker_inf];rfl

theorem point_eq [IsDedekindDomain A] {I J : (Ideal A)⁰}
    (hI : Clean I.val N) (hJ : Clean J.val N)
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    point πN o I.val.toAddSubgroup = point πN o J.val.toAddSubgroup := by
  obtain ⟨a,b,ha,hb,hab⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  have ha' : o.i a ≠ 0 := fun e => ha (o.inj (e.trans (map_zero o.i).symm))
  have hb' : o.i b ≠ 0 := fun e => hb (o.inj (e.trans (map_zero o.i).symm))
  have sc (L M : AddSubgroup A) (he : scale a L = scale b M) :
      scale ((o.i b)⁻¹ * o.i a) (L.map o.i.toAddMonoidHom) = M.map o.i.toAddMonoidHom := by
    rw [← scale_mul,scale_image,he,← scale_image,scale_mul,inv_mul_cancel₀ hb',scale_one]
  apply Quotient.sound
  refine ⟨_,mul_ne_zero (inv_ne_zero hb') ha',sc _ _ ?_,sc _ _ ?_⟩
  · rw [level_ideal πN hI,level_ideal πN hJ,scale_ideal,scale_ideal,← mul_assoc,hab,mul_assoc]
  rw [scale_ideal,scale_ideal,hab]

theorem prime_clean (g : A →+* ZMod q) (hn : q.Coprime N) :
    Clean (RingHom.ker g) N := by
  have hc : IsCoprime (q:ℤ) (N:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime];simpa using hn
  have hc' : IsCoprime (q:A) (N:A) := by simpa using hc.map (Int.castRingHom A)
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  exact ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc').ge.trans
    (sup_le_sup_right (Ideal.span_le.mpr (by simp)) _)

structure Reps (A : Type) [CommRing A] [IsDedekindDomain A] (N q : ℕ) where
  rep : ClassGroup A → (Ideal A)⁰
  at_class : ∀ c, ClassGroup.mk0 (rep c) = c
  hN : ∀ c, Clean (rep c).val N
  hq : ∀ c, Clean (rep c).val q

theorem reps_exist [IsDedekindDomain A] [CharZero A] (hn : 0 < N) (hq : 0 < q) :
    Nonempty (Reps A N q) := by
  choose r hr hs ht using fun c : ClassGroup A => clean_class c hn hq
  exact ⟨⟨r,hr,hs,ht⟩⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.point_eq
#print axioms DotsCurve.Center.Receiver.CM.reps_exist