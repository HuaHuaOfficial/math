import RootQuadraticResidue
import AstraSqrtTwoReduced

/-! Actual residue reciprocity with the reduced arithmetic data discharged. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootQR
open AstraSqrtTwo
variable {d q : ℕ} [Fact d.Prime] [Fact q.Prime] {a b c e : ℤ}

theorem reciprocity (hne : q≠d) (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : 0<b)
    (ha4 : a ≡ 1 [ZMOD 4]) (hb4 : b ≡ 0 [ZMOD 4])
    (hc : c^2-2*e^2=(q:ℤ)) (hc0 : 0<c) (he : 0<e) :
    IsSquare ((a:ZMod q)-(b:ZMod q)*c/e) ↔
    IsSquare ((c:ZMod d)-(e:ZMod d)*a/b) := by
  obtain ⟨g,B,E,T,R⟩ := reduced (Fact.out : d.Prime) (Fact.out : q.Prime)
    hne ha hb ha4 hb4 hc hc0 he
  exact reduced_square R hd hq ha hc

theorem reciprocity_at_roots (hne : q≠d) (hd : d%8=7) (hq : q%8=1 ∨ q%8=7)
    (ha : a^2-2*b^2= -(d:ℤ)) (hb : 0<b)
    (ha4 : a ≡ 1 [ZMOD 4]) (hb4 : b ≡ 0 [ZMOD 4])
    (hc : c^2-2*e^2=(q:ℤ)) (hc0 : 0<c) (he : 0<e)
    (u : ZMod q) (v : ZMod d)
    (hu : (c:ZMod q)+(e:ZMod q)*u=0) (hv : (a:ZMod d)+(b:ZMod d)*v=0) :
    IsSquare ((a:ZMod q)+(b:ZMod q)*u) ↔
    IsSquare ((c:ZMod d)+(e:ZMod d)*v) := by
  obtain ⟨g,B,E,T,R⟩ := reduced (Fact.out : d.Prime) (Fact.out : q.Prime)
    hne ha hb ha4 hb4 hc hc0 he
  have heq : (e:ZMod q)≠0 := fun h => R.qe ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hbd : (b:ZMod d)≠0 := fun h => R.db ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hue : u= -(c:ZMod q)/e := by
    apply (eq_div_iff heq).mpr
    linear_combination hu
  have hve : v= -(a:ZMod d)/b := by
    apply (eq_div_iff hbd).mpr
    linear_combination hv
  have hl : (a:ZMod q)+(b:ZMod q)*u=(a:ZMod q)-(b:ZMod q)*c/e := by rw [hue]; ring
  have hr : (c:ZMod d)+(e:ZMod d)*v=(c:ZMod d)-(e:ZMod d)*a/b := by rw [hve]; ring
  rw [hl,hr]
  exact reduced_square R hd hq ha hc

theorem exists_reciprocal (hne : q≠d) (hd : d%8=7) (hq : q%8=1 ∨ q%8=7) :
    ∃ a b c e : ℤ, a^2-2*b^2= -(d:ℤ) ∧ 0<b ∧ a ≡ 1 [ZMOD 4] ∧ b ≡ 0 [ZMOD 4] ∧
      c^2-2*e^2=(q:ℤ) ∧ 0<c ∧ 0<e ∧
      ∀ (u : ZMod q) (v : ZMod d),
        (c:ZMod q)+(e:ZMod q)*u=0 → (a:ZMod d)+(b:ZMod d)*v=0 →
        (IsSquare ((a:ZMod q)+(b:ZMod q)*u) ↔ IsSquare ((c:ZMod d)+(e:ZMod d)*v)) := by
  obtain ⟨a,b,ha,hb,ha4,hb4⟩ := negative_rep_eight (Fact.out : d.Prime) hd
  obtain ⟨c,e,hc,hc0,he⟩ := positive_rep (Fact.out : q.Prime) hq
  exact ⟨a,b,c,e,ha,hb,ha4,hb4,hc,hc0,he,
    fun u v hu hv => reciprocity_at_roots hne hd hq ha hb ha4 hb4 hc hc0 he u v hu hv⟩

end G5.RootQR
#print axioms G5.RootQR.reciprocity
#print axioms G5.RootQR.reciprocity_at_roots
#print axioms G5.RootQR.exists_reciprocal
