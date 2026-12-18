import DotsGeometricReduction
import DotsCartanRadical
import Mathlib.RingTheory.Localization.Integral

/-! CP296. Uniform finite exclusion before choosing any auxiliary prime.
Every algebraic coordinate separately has good residue and trivial inertia
away from finitely many rational primes. For the second assertion it is
essential to exclude collisions between different conjugates. -/
set_option autoImplicit false
noncomputable section
namespace DotsCurve.CM
open NumberField MulAction G5.AstraFrob AstraSelmer Good TameLine
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k}

def UnitAt (ρ : ZI →+* k) (x : AA) : Prop := ∃ u : k, u≠0 ∧ Sp ρ x u

theorem cleared (x : AA) : ∃ (n : ℕ) (z : ZI), n ≠ 0 ∧
    (n:AA) * x = algebraMap ZI AA z := by
  have h : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ AA).mpr
    (Algebra.IsIntegral.isIntegral (R:=ℚ) x).isAlgebraic
  obtain ⟨n,z,hn,he⟩ := h.exists_nsmul_eq ZI
  exact ⟨n,z,hn,by rwa [←nsmul_eq_mul]⟩

theorem finite_denominator (x : AA) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      x ∈ store ρ := by
  obtain ⟨n,z,hn,he⟩ := cleared x
  refine ⟨n,fun q hq k _ _ ρ => Good.fraction (ρ:=ρ) (x:=x) (b:=(n:ZI)) (a:=z) ?_ ?_⟩
  · rw [map_natCast]
    exact fun h => hq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((CharP.cast_eq_zero_iff k q n).mp h))
  · rw [map_natCast,mul_comm,he]

theorem finite_units (S : Finset AA) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      ∀ x ∈ S, x≠0 → UnitAt ρ x := by
  choose b hb using finite_denominator
  refine ⟨S.sup (fun x => max (b x) (b x⁻¹)),?_⟩
  intro q hq k _ _ ρ x hx h0
  have ht := lt_of_le_of_lt (Finset.le_sup (f:=fun z => max (b z) (b z⁻¹)) hx) hq
  obtain ⟨u,hu⟩ := mem_store.mp (hb x q (max_lt_iff.mp ht).1 k ρ)
  obtain ⟨v,hv⟩ := mem_store.mp (hb x⁻¹ q (max_lt_iff.mp ht).2 k ρ)
  have h := hu.mul hv
  rw [mul_inv_cancel₀ h0] at h
  exact ⟨u,left_ne_zero_of_mul_eq_one (h.unique (Sp.one ρ)),hu⟩

theorem finite_inertia_at (x : AA) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      ∀ g : GI, Inertia ρ g → g x=x := by
  obtain ⟨n,z,hn,he⟩ := cleared x
  let S := (finite_faces z).toFinset.image (fun w => algebraMap ZI AA (w-z))
  obtain ⟨B,hB⟩ := finite_units S
  refine ⟨B,?_⟩
  intro q hq k _ _ ρ g hg
  have hm : algebraMap ZI AA (g • z-z) ∈ S := by
    exact Finset.mem_image.mpr ⟨g • z,(finite_faces z).mem_toFinset.mpr
      (mem_orbit_iff.mpr ⟨g,rfl⟩),rfl⟩
  have hz : algebraMap ZI AA (g • z-z)=0 := by
    by_contra h
    obtain ⟨u,hu,hs⟩ := hB q hq k ρ _ hm h
    apply hu
    rw [hs.unique (Sp.integral ρ (g • z-z)),map_sub,hg,sub_self]
  rw [map_sub,sub_eq_zero] at hz
  change g (algebraMap ZI AA z) = _ at hz
  rw [←he,map_mul,map_natCast] at hz
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hz

theorem finite_inertia (S : Finset AA) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      ∀ g : GI, Inertia ρ g → ∀ x ∈ S, g x=x := by
  choose b hb using finite_inertia_at
  exact ⟨S.sup b,fun q hq k _ _ ρ g hg x hx =>
    hb x q (lt_of_le_of_lt (Finset.le_sup (f:=b) hx) hq) k ρ g hg⟩

def Clean (ρ : ZI →+* k) (l : AA) : Prop :=
  UnitAt ρ l ∧ UnitAt ρ (1-l)

theorem initial (S : Finset AA) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      (∀ g : GI, Inertia ρ g → ∀ z ∈ S, g z=z) ∧
      ∀ l ∈ S, l≠0 → l≠1 → Clean ρ l := by
  obtain ⟨B,hB⟩ := finite_units (S ∪ S.image (fun z => 1-z))
  obtain ⟨C,hC⟩ := finite_inertia S
  refine ⟨max B C,?_⟩
  intro q hq k _ _ ρ
  obtain ⟨hb,hc⟩ := max_lt_iff.mp hq
  refine ⟨hC q hc k ρ,fun l hl hz ho => ?_⟩
  exact ⟨hB q hb k ρ l (Finset.mem_union_left _ hl) hz,
    hB q hb k ρ (1-l) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))
      (sub_ne_zero.mpr (Ne.symm ho))⟩

variable {x y : AA} {u v : k}

theorem UnitAt.ne (h : UnitAt ρ x) : x≠0 := by
  obtain ⟨u,hu,h⟩ := h
  rintro rfl
  exact hu (h.unique (Sp.zero ρ))

theorem UnitAt.good (h : UnitAt ρ x) : x∈store ρ := by
  obtain ⟨u,_,h⟩ := h
  exact ⟨u,h⟩

theorem UnitAt.mul (h : UnitAt ρ x) (g : UnitAt ρ y) : UnitAt ρ (x*y) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  exact ⟨u*v,mul_ne_zero hu hv,h.mul g⟩

theorem UnitAt.inv (h : UnitAt ρ x) : UnitAt ρ x⁻¹ := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u⁻¹,inv_ne_zero hu,h.inv hu⟩

theorem UnitAt.div (h : UnitAt ρ x) (g : UnitAt ρ y) : UnitAt ρ (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul g.inv

theorem UnitAt.equiv (h : UnitAt ρ x) (g : Sp ρ x u) : u≠0 := by
  obtain ⟨v,hv,h⟩ := h
  rw [g.unique h]
  exact hv

theorem UnitAt.prod {J : Type*} {s : Finset J} {f : J → AA}
    (h : ∀ j ∈ s, UnitAt ρ (f j)) : UnitAt ρ (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact ⟨1,one_ne_zero,Sp.one ρ⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem spSub (h : Sp ρ x u) (g : Sp ρ y v) : Sp ρ (x-y) (u-v) := by
  simp only [sub_eq_add_neg]
  exact h.add g.neg

theorem spDiv (h : Sp ρ x u) (g : Sp ρ y v) (hv : v≠0) : Sp ρ (x/y) (u/v) := by
  simp only [div_eq_mul_inv]
  exact h.mul (g.inv hv)

theorem clean_flip (h : Clean ρ x) : Clean ρ (1-x) :=
  ⟨h.2,by simpa only [sub_sub_cancel] using (h.1 : UnitAt ρ x)⟩

/-- Degree of multiplication by 1+2nω, for the oriented order
ω²+bω+Nc=0, b²+p=4Nc.  The norm is odd independently of n. -/
def degree (p b n : ℕ) : ℕ :=
  ((1-(n:ℤ)*b)^2 + p*(n:ℤ)^2).natAbs

theorem degree_cast (R : Type*) [CommRing R] (p b n : ℕ) :
    (degree p b n : R) = (1-(n:R)*b)^2 + p*(n:R)^2 := by
  have he : (degree p b n : ℤ) = (1-(n:ℤ)*b)^2 + p*(n:ℤ)^2 :=
    Int.natAbs_of_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)))
  simpa using congrArg (Int.castRingHom R) he

theorem degree_odd {p b N c : ℕ} (he : b^2+p=4*N*c) (n : ℕ) :
    Odd (degree p b n) := by
  rw [←Int.odd_natCast,degree_cast]
  refine ⟨(n:ℤ)*((2:ℤ)*n*N*c-b),?_⟩
  have he' : (b:ℤ)^2+p=4*N*c := by exact_mod_cast he
  linear_combination (n:ℤ)^2*he'

variable {p q n b N c : ℕ}

theorem degree_avoids [Fact q.Prime] (hi : ¬ IsSquare (-(p:ZMod q))) (b n : ℕ) :
    ¬q∣degree p b n := by
  intro hd
  have hx := (CharP.cast_eq_zero_iff (ZMod q) q _).mpr hd
  rw [degree_cast] at hx
  by_cases hn : (n:ZMod q)=0
  · simp [hn] at hx
  apply hi
  refine ⟨(1-(n:ZMod q)*b)/n,?_⟩
  rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hn)]
  linear_combination -hx

theorem alpha_no_root [Fact q.Prime] (hi : ¬ IsSquare (-(p:ZMod q))) (b : ℕ) (hn : ¬q∣n) :
    ∀ r : ZMod q, r^2 ≠ -((degree p b n):ZMod q) + (2:ZMod q)*(1-(n:ZMod q)*b)*r := by
  intro r hr
  rw [degree_cast] at hr
  have hn' : (n:ZMod q)≠0 := fun h => hn ((CharP.cast_eq_zero_iff _ q n).mp h)
  apply hi
  refine ⟨(r-(1-(n:ZMod q)*b))/n,?_⟩
  rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero 2 hn')]
  linear_combination -hr

theorem alpha_relation {R : Type*} [CommRing R] {w : R} (he : b^2+p=4*N*c)
    (hw : w^2+(b:R)*w+(N:R)*c=0) (n : ℕ) :
    (1+2*(n:R)*w)^2 = -(degree p b n:R)+(2:R)*(1-(n:R)*b)*(1+2*(n:R)*w) := by
  have he' : (b:R)^2+p=4*N*c := by simpa using congrArg (Nat.castRingHom R) he
  rw [degree_cast]
  linear_combination 4*(n:R)^2*hw+(n:R)^2*he'

end DotsCurve.CM
#print axioms DotsCurve.CM.degree_odd
#print axioms DotsCurve.CM.degree_avoids
#print axioms DotsCurve.CM.alpha_no_root
#print axioms DotsCurve.CM.alpha_relation
#print axioms DotsCurve.CM.finite_units
#print axioms DotsCurve.CM.finite_inertia
#print axioms DotsCurve.CM.initial
