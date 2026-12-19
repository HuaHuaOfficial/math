import ReciprocalSums.KummerTheory.Bundle
import ReciprocalSums.CMForms.CMExclude
import ReciprocalSums.Diophantine.TameEdges

/-! The unit and fixed-element conditions in the SAME ρ as the preceding construction.
Here β is the marked CM source parameter, not the rational target sample.
Neither an inertia orbit nor an unramified coefficient ring is assumed. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.CM.RealSlope
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.Diophantine.Division ReciprocalSums.Diophantine.Division.Kummer Good TameLine
open WeierstrassCurve
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
  {q : ℕ} [Fact q.Prime] [CharP k q] {β : AA}

theorem as_range {x : AA} : x ∈ Set.range (inc ρ) ↔ x ∈ store ρ := by
  constructor
  · rintro ⟨a,rfl⟩; exact a.property
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩

include q in
theorem place (ρ : ZI →+* k) : Place (inc ρ) (drop ρ) where
  inj := fun _ _ h => Subtype.ext h
  total := fun x => by
    rw [as_range,as_range]
    exact valuation (ℓ:=q) ρ x
  units := fun a ha => as_range.mpr ⟨_,(spec ρ a).inv ha⟩

theorem reg {x : AA} (h : Reg (inc ρ) (drop ρ) x) : UnitAt ρ x := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨_,ha,spec ρ a⟩

theorem good_zero (hb : Clean ρ β) : (E β).IsElliptic :=
  elliptic hb.1.ne (fun h => hb.2.ne (by rw [h,sub_self]))

omit [Fact q.Prime] in
theorem good_model (hq : 2 < q) (hb : Clean ρ β) :
    ∃ W : WeierstrassCurve (store ρ), W.map (inc ρ) = E β ∧ (W.map (drop ρ)).IsElliptic := by
  let a : store ρ := ⟨β,hb.1.good⟩
  let W : WeierstrassCurve (store ρ) := ⟨0,-(1+a),0,a,0⟩
  have he {L : Type} [Field L] (f : store ρ →+* L) : W.map f = E (f a) := by
    ext <;> simp [W,E,WeierstrassCurve.map]
  refine ⟨W,he (inc ρ),?_⟩
  rw [he]
  have h2 : (2:k) ≠ 0 := by
    intro h
    have hh : ((2:ℕ):k) = 0 := by simpa only [Nat.cast_ofNat] using h
    exact hq.not_ge (Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff k q 2).mp hh))
  have h0 : drop ρ a ≠ 0 := hb.1.equiv (spec ρ a)
  have h1 : 1 - drop ρ a ≠ 0 := hb.2.equiv (spSub (Sp.one ρ) (spec ρ a))
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [discriminant,show (16:k) = 2^4 by norm_num]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h0)) (pow_ne_zero _ h1)

variable {R : Affine AA}

include q in
theorem small {P : R.Point} (hp : P ≠ 0) (h : Out (inc ρ) P) :
    xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0 := by
  obtain ⟨hx,a,ha,hr⟩ := (place (q:=q) ρ).small (h.resolve_left hp)
  exact ⟨hx,by rw [←ha,←hr]; exact spec ρ a⟩

include q in
theorem deep_unit {P Q : R.Point} (hp : P ≠ 0)
    (h : Out (inc ρ) P) (hu : UnitAt ρ (xc P / xc Q)) :
    Deep (inc ρ) (xc P) Q := by
  obtain ⟨hx,h'⟩ := small (q:=q) hp h
  have hy : xc Q ≠ 0 := fun he => hu.ne (by rw [he,div_zero])
  obtain ⟨c,_,hc'⟩ := hu
  have ht := hc'.mul h'
  rw [div_mul_eq_mul_div,mul_inv_cancel₀ hx,one_div,mul_zero] at ht
  have hr : xc Q ∉ Set.range (inc ρ) := by
    intro hg
    obtain ⟨z,hz⟩ := as_range.mp hg
    have he := hz.mul ht
    rw [mul_inv_cancel₀ hy,mul_zero] at he
    exact zero_ne_one (he.unique (Sp.one ρ))
  exact ⟨Or.inr hr,Or.inr (as_range.mpr ⟨c,hc'⟩)⟩

theorem odd_integral (hq : 2 < q) (hb : Clean ρ β)
    {N : ℕ} (ho : Odd N) (hn : ¬q ∣ N)
    {P : Points β} (hp : P ≠ 0) (ht : N • P = 0) :
    xc P ∈ store ρ := by
  obtain ⟨W,hw,_⟩ := good_model hq hb
  have he (D : Affine AA) (hD : W.map (inc ρ) = D)
      (Q : D.Point) (hz : Q ≠ 0) (ht' : N • Q = 0) : xc Q ∈ store ρ := by
    subst D
    exact as_range.mp (integral_odd_x (W:=W) (place (q:=q) ρ) ho hn hz ht')
  exact he _ hw P hp ht

variable {M : Type*} [AddCommGroup M] [Fintype M]
  {u w : ℤ} [IsAlgClosed k]

def Fixed (ρ : ZI →+* k) (q : ℕ) (P : R.Point) : Prop :=
  ∃ s : AA, TameLine.Slope ρ q (q+1) s ∧
    ∀ g : GI, (∃ m : ℕ, ∀ i : ℕ, i • P ≠ 0 → g (xc (i • P)) = xc (i • (m • P))) → g s = s

theorem geometric (W : WeierstrassCurve (store ρ))
    [(W.map (drop ρ)).IsElliptic] (hW : W.map (inc ρ) = R) [R.IsElliptic]
    (hq : 2 < q) (hM : Fintype.card M = q^2) (j : M →+ R.Point) (hj : Function.Injective j)
    (hz : ∀ a, q • j a = 0) (T : M →+ M)
    (ht : ∀ a, T (T a) = u • a + w • T a)
    (hn : ReciprocalSums.ComplexMultiplication.IrreducibleAt u w q)
    (hk : ∀ a, j a ≠ 0 → j (T a) ≠ 0 → xc (j a) ≠ 0 → Sp ρ (xc (j a))⁻¹ 0 →
      UnitAt ρ (xc (j a) / xc (j (T a))))
    {P : R.Point} (hp : P ≠ 0) (hP : q • P = 0) : Fixed ρ q P := by
  subst R
  have v := place (q:=q) ρ
  have h : Uniform (inc ρ) W q := by
    refine uniform_chart v hq hM j hj hz T ht hn ?_
    intro a ha
    by_cases h₁ : j (T a) = 0
    · exact ⟨Or.inl h₁,Or.inl h₁⟩
    have h₀ : j a ≠ 0 := by
      intro h'
      have ha' : a = 0 := hj (h'.trans (map_zero j).symm)
      exact h₁ (by rw [ha',map_zero T,map_zero j])
    obtain ⟨hx,hs⟩ := small (q:=q) h₀ ha
    exact deep_unit (q:=q) h₀ ha (hk a h₀ h₁ hx hs)
  refine ⟨param q P,reg (parameter v hq h hp hP),?_⟩
  rintro g ⟨m,hm⟩
  have hn₀ : m • P ≠ 0 := by
    intro he
    have hg : g (xc P) = 1 := by
      have h' := hm 1 (by rwa [one_smul])
      rw [one_smul,one_smul,he] at h'
      exact h'
    exact ((h.1 P hP).resolve_left hp) ⟨1,by rw [map_one];exact (g.injective (hg.trans (map_one g).symm)).symm⟩
  exact param_stable hp hP g.toRingHom hn₀ hm

theorem marked (hq : 2 < q) (hb : Clean ρ β)
    {p b n : ℕ} (hi : ¬IsSquare (-(p:ZMod q))) (hd : ¬q ∣ n) :
    ∀ (_hM : Fintype.card M = q^2) (j : M →+ Points β), Function.Injective j →
      (∀ a, q • j a = 0) → ∀ T : M →+ M,
      (∀ a, T (T a) = (-(degree p b n : ℤ)) • a + (2*(1-(n:ℤ)*b)) • T a) →
      (∀ a, j a ≠ 0 → j (T a) ≠ 0 → xc (j a) ≠ 0 → Sp ρ (xc (j a))⁻¹ 0 →
         UnitAt ρ (xc (j a) / xc (j (T a)))) →
      ∀ P : Points β, P ≠ 0 → q • P = 0 → Fixed ρ q P := by
  let _ := good_zero hb
  intro hM j hj hz T ht hk P hp hP
  obtain ⟨W,hw,hs⟩ := good_model hq hb
  let _ := hs
  refine geometric W hw hq hM j hj hz T ht ?_ hk hp hP
  intro z
  simpa using alpha_no_root hi b hd z

end ReciprocalSums.EllipticCurves.CM.RealSlope
