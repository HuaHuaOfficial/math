import AstraTameLocalRing

/-!
# The mod-two orbit polynomial of an odd-order root of unity

Squaring permutes the finite orbit. Its reduced orbit polynomial
has coefficients fixed by Frobenius and hence by every Galois element.
-/
noncomputable section
namespace AstraTame
open AstraSelmer Polynomial Finset
open scoped Classical

variable {ζ : B2} {n : ℕ}

theorem orbit_finset (hn : Odd n) (hz : ζ^n=1) :
    ∃ s : Finset B2, ζ ∈ s ∧ (∀ x ∈ s, ∃ i : ℕ, x=ζ^(2^i)) ∧
      Set.InjOn (fun x : B2 => x^2) s ∧ s.image (fun x => x^2)=s := by
  let S : Set B2 := {x | ∃ i : ℕ, x=ζ^(2^i)}
  have hSn (x : B2) (hx : x ∈ S) : x^n=1 := by
    obtain ⟨i,rfl⟩ := hx
    rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]
  have hn0 : n≠0 := by obtain ⟨i,hi⟩ := hn;omega
  have hs : S.Finite := by
    let D := (X^n-1 : B2[X])
    have hd : D≠0 := by
      intro h
      have ht := congrArg (Polynomial.eval (0:B2)) h
      simp [D,hn0] at ht
    apply (D.roots.toFinset.finite_toSet).subset
    intro x hx
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hd,IsRoot.def]
    simp [D,hSn x hx]
  let s := hs.toFinset
  have hs' (x : B2) : x ∈ s ↔ x ∈ S := hs.mem_toFinset
  have hi : Set.InjOn (fun x : B2 => x^2) s := by
    intro a ha b hb he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact h
    have h1 := hSn a ((hs' a).mp ha)
    rw [h,hn.neg_pow,hSn b ((hs' b).mp hb)] at h1
    exact False.elim (by norm_num at h1)
  refine ⟨s,(hs' ζ).mpr ⟨0,by simp⟩,fun x hx => (hs' x).mp hx,hi,
    Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injOn hi).symm.le⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i,hi⟩ := (hs' y).mp hy
  exact (hs' _).mpr ⟨i+1,by rw [hi,←pow_mul,←pow_succ]⟩

def orbitPoly (s : Finset B2) : B2[X] := ∏ x ∈ s, (X-C x)

theorem orbit_frob (s : Finset B2) (hi : Set.InjOn (fun x : B2 => x^2) s)
    (he : s.image (fun x => x^2)=s) :
    ∀ i, (red2 ((orbitPoly s).coeff i))^2=red2 ((orbitPoly s).coeff i) := by
  let := red2_char
  have hh : ((orbitPoly s).map red2).map (frobenius k2 2)=(orbitPoly s).map red2 := by
    simp only [orbitPoly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      frobenius_def]
    conv_rhs => rw [←he]
    rw [Finset.prod_image hi]
    simp only [map_pow]
  intro i
  have h := congrArg (fun p : k2[X] => p.coeff i) hh
  simpa only [Polynomial.coeff_map,frobenius_def] using h

theorem orbit_residue (hn : Odd n) (hz : ζ^n=1) (σ : Γ ℚ_[2]) :
    ∃ i : ℕ, red2 (integral2 σ ζ)=red2 (ζ^(2^i)) := by
  obtain ⟨s,hζ,hs,hi,he⟩ := orbit_finset hn hz
  have hh : (orbitPoly s).map (red2.comp (integral2 σ))=(orbitPoly s).map red2 := by
    ext i
    rw [Polynomial.coeff_map,Polynomial.coeff_map,RingHom.comp_apply]
    exact red2_fixed σ _ (orbit_frob s hi he i)
  have h : Polynomial.eval (red2 (integral2 σ ζ)) ((orbitPoly s).map red2)=0 := by
    rw [←hh]
    simp only [orbitPoly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    exact Finset.prod_eq_zero hζ (sub_self _)
  simp only [orbitPoly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at h
  obtain ⟨x,hx,he'⟩ := Finset.prod_eq_zero_iff.mp h
  obtain ⟨i,rfl⟩ := hs x hx
  exact ⟨i,sub_eq_zero.mp he'⟩

end AstraTame
#print axioms AstraTame.orbit_finset
#print axioms AstraTame.orbit_frob
#print axioms AstraTame.orbit_residue
