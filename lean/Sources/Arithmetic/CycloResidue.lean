import Mathlib

/-!
# Frobenius on cyclotomic and quartic residues

The residue field may be an arbitrary field of characteristic p. The
prime field is detected by the p roots of X^p-X. Reduction is injective
on roots of unity of order prime to p by the geometric-series identity.
-/
noncomputable section
namespace AstraSelmer
open Finset Polynomial

variable {p n M : ℕ} {k R : Type*} [Field k] [CommRing R] [IsDomain R]

theorem reduce_torsion (ρ : R →+* k) (hn : (n:k)≠0)
    {x : R} (hx : x^n=1) (he : ρ x=1) : x=1 := by
  by_contra h
  have hg := geom_sum_mul x n
  rw [hx,sub_self] at hg
  have hs := congrArg ρ ((mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h))
  simp [he] at hs
  exact hn hs

theorem reduce_primitive (ρ : R →+* k) (hn : (n:k)≠0)
    {ζ : R} (hζ : IsPrimitiveRoot ζ n) : IsPrimitiveRoot (ρ ζ) n := by
  refine ⟨by rw [←map_pow,hζ.pow_eq_one,map_one],?_⟩
  intro i hi
  exact hζ.dvd_of_pow_eq_one i (reduce_torsion ρ hn
    (by rw [←pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]) (by rw [map_pow,hi]))

variable [hp : Fact p.Prime] [CharP k p]

theorem fixed_of_frobenius {x : k} (h : x^p=x) :
    ∃ a : ZMod p, ZMod.castHom (dvd_refl p) k a=x := by
  classical
  let f := ZMod.castHom (dvd_refl p) k
  let A := (Finset.univ : Finset (ZMod p)).image f
  let P := (X^p-X : k[X])
  have hd : P.natDegree=p := natDegree_X_pow_sub_X hp.out.one_lt
  have hn : P≠0 := by intro hz;rw [hz,natDegree_zero] at hd;exact hp.out.ne_zero hd.symm
  have hm (y : k) (hy : y^p=y) : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot.def]
    simp [P,hy]
  have hs : A ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨a,-,rfl⟩ := mem_image.mp hy
    exact hm _ (by rw [←map_pow,ZMod.pow_card])
  have hc : A.card=p := by
    rw [show A=Finset.univ.image f from rfl,card_image_of_injective _ f.injective,
      card_univ,ZMod.card]
  have ht : A=P.roots.toFinset := Finset.eq_of_subset_of_card_le hs
    (by rw [hc,←hd]; exact P.roots.toFinset_card_le.trans (card_roots' P))
  have hx := hm x h
  rw [←ht] at hx
  obtain ⟨a,-,ha⟩ := mem_image.mp hx
  exact ⟨a,ha⟩

omit hp [CharP k p] in
theorem cyclo_congruence {ζ : k} (hM : Odd M) (hζ : IsPrimitiveRoot ζ (16*M))
    (hf : ζ^(8*M-1)=ζ^p) : p%16=7 ∧ M ∣ p+1 := by
  have hMo := Nat.odd_iff.mp hM
  have hpos : 0<16*M := by omega
  have he := ((hζ.isOfFinOrder hpos.ne').pow_eq_pow_iff_modEq.mp hf).symm
  rw [←hζ.eq_orderOf] at he
  have ha := he.of_dvd (dvd_mul_right 16 M)
  have hb := (he.of_dvd (dvd_mul_left M 16)).add_right 1
  rw [show 8*M-1+1=8*M by omega] at hb
  constructor
  · unfold Nat.ModEq at ha
    omega
  exact Nat.modEq_zero_iff_dvd.mp (hb.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M 8)))

end AstraSelmer
#print axioms AstraSelmer.reduce_primitive
#print axioms AstraSelmer.fixed_of_frobenius
#print axioms AstraSelmer.cyclo_congruence
