import AstraTwistedPlaces
import AstraReciprocity

/-!
# The global test forces an even valuation at the new prime

No pairing or parity assertion about a Tate–Shafarevich group is used.
The real factor vanishes since the norm class and l are both positive.
-/
noncomputable section
namespace AstraTwisted
open AstraHilbert Finset
variable {l X u v m : ℚ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem remaining_place (ho : ℓ≠2) (hl : 0<l) (hX : 0<X) (hu : u≠0) (hv : v≠0)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], p≠ℓ →
      test (l:ℚ_[p]) (X:ℚ_[p]) (u:ℚ_[p]) (v:ℚ_[p])=0) :
    test (l:ℚ_[ℓ]) (X:ℚ_[ℓ]) (u:ℚ_[ℓ]) (v:ℚ_[ℓ])=0 := by
  have h₀ := mul_pos hl hX
  obtain ⟨A,hA⟩ := reciprocity hl.ne' hX.ne'
  obtain ⟨B,hB⟩ := reciprocity h₀.ne' hu
  obtain ⟨C,hC⟩ := reciprocity hX.ne' (mul_ne_zero (by norm_num : (-2:ℚ)≠0) hv)
  let n := A+B+C+ℓ+1
  let f := fun p : ℕ => atOdd p l X + atOdd p (l*X) u + atOdd p X (-2*v)
  have hf (p : ℕ) [Fact p.Prime] (hp : p≠2) :
      f p=test (l:ℚ_[p]) (X:ℚ_[p]) (u:ℚ_[p]) (v:ℚ_[p]) := by
    simp only [f,test,atOdd_prime hp,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat]
  have hf₀ (p : ℕ) (_ : p∈range n) (hp : p≠ℓ) : f p=0 := by
    by_cases hq : p.Prime ∧ p≠2
    · have fp : Fact p.Prime := ⟨hq.1⟩
      rw [hf p hq.2,h p hp]
    simp only [f,atOdd_else hq,add_zero]
  have hs : ∑ p ∈ range n, f p=0 := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,hA n (by unfold n;omega),hB n (by unfold n;omega),
      hC n (by unfold n;omega)]
    have hR (a b : ℚ) (ha : 0<a) : realBit a b=0 := by simp [realBit,not_lt.mpr ha.le]
    rw [hR _ _ hl,hR _ _ h₀,hR _ _ hX,add_zero,add_zero,add_zero,
      Rat.cast_mul,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat]
    exact h 2 ho.symm
  rw [sum_eq_single_of_mem ℓ (mem_range.mpr (by unfold n;omega)) hf₀,hf ℓ ho] at hs
  exact hs

/-- Local splitting and residue prescriptions on the auxiliary prime. -/
def Companion (l m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ℓ≠2 ∧ ‖(m:ℚ_[ℓ])‖=1 ∧ ‖(l:ℚ_[ℓ])‖=1 ∧
    IsSquare (m:ℚ_[ℓ]) ∧ IsSquare (l:ℚ_[ℓ]) ∧
    (∀ r : ℚ_[ℓ], r^2=(m:ℚ_[ℓ]) → ¬IsSquare (2*(1+r))) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], p≠ℓ →
      IsSquare (-(ℓ:ℚ_[p])) ∨ (p≠2 ∧ ‖(m:ℚ_[p])‖=1 ∧ ‖(l:ℚ_[p])‖=1))

def Everywhere (l m : ℚ) (ℓ : ℕ) (u v : ℚ) : Prop :=
  Local (l:ℝ) (m:ℝ) ℓ u v ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], Local (l:ℚ_[p]) m ℓ u v)

@[simp, norm_cast] theorem cast_norm {k : Type*} [Field k] [CharZero k] (l u v : ℚ) :
    ((quadNorm l u v : ℚ):k) = quadNorm (l:k) u v := by simp [quadNorm]

theorem real_positive (hm : 0 < m) (he : l+m=1)
    (hn : quadNorm l u v≠0) (g : Everywhere l m ℓ u v) :
    0<quadNorm l u v := by
  obtain ⟨x,y,hx,hy,_,h,hb⟩ := g.1
  have hℓ' : (0:ℝ)<ℓ := by exact_mod_cast hℓ.out.pos
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (l:ℝ)+m=1 := by exact_mod_cast he
  have hn' : quadNorm (l:ℝ) u v≠0 := by exact_mod_cast hn
  have hx' : 0<x := by
    rcases lt_or_gt_of_ne hx with hx|hx
    · have hk : 0<x^2-2*(ℓ:ℝ)*(1+m)*x+(ℓ:ℝ)^2*l^2 := by
        rw [sub_eq_add_neg,←mul_neg]
        have ha : 0 < -x := neg_pos.mpr hx
        positivity
      exact ((mul_neg_of_neg_of_pos hx hk).not_ge (h ▸ sq_nonneg y)).elim
    exact hx
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp (norm_over_x hn' h₁ h hy hb)
  have hp : 0≤quadNorm (l:ℝ) u v := by rw [div_eq_iff hx] at ha;rw [ha];positivity
  have hpos := lt_of_le_of_ne hp hn'.symm
  exact_mod_cast hpos

theorem even_at_companion (hl : 0<l) (hm : 0 < m) (he : l+m=1)
    (h : Companion l m ℓ) (hu : u≠0) (hv : v≠0) (hn : quadNorm l u v≠0)
    (g : Everywhere l m ℓ u v) : Even (padicValRat ℓ (quadNorm l u v)) := by
  obtain ⟨ho,hm',hl',hm₂,hl₂,ht,hrest⟩ := h
  have hX := real_positive hm he hn g
  have H (p : ℕ) [Fact p.Prime] (hp : p≠ℓ) :
      test (l:ℚ_[p]) (quadNorm l u v:ℚ) (u:ℚ_[p]) (v:ℚ_[p])=0 := by
    rw [cast_norm]
    have h₁ : (l:ℚ_[p])+m=1 := by exact_mod_cast he
    have hn' : quadNorm (l:ℚ_[p]) u v≠0 := by exact_mod_cast hn
    have hu' : (u:ℚ_[p])≠0 := Rat.cast_ne_zero.mpr hu
    have hv' : (v:ℚ_[p])≠0 := Rat.cast_ne_zero.mpr hv
    rcases hrest p hp with hs|⟨hq,hu₁,hu₂⟩
    · exact local_old h₁ (Rat.cast_ne_zero.mpr hl.ne') (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
        hs hu' hv' hn' (g.2 p)
    exact (local_good hq h₁ hu₁ hu₂ (outside_unit hp) hu' hv' hn' (g.2 p)).2
  have h₀ := remaining_place ho hl hX hu hv H
  rw [cast_norm] at h₀
  rw [←Padic.valuation_ratCast,cast_norm]
  by_contra hodd
  have h₁ : (l:ℚ_[ℓ])+m=1 := by exact_mod_cast he
  have hnew := local_new ho h₁ hm' hl' hm₂ hl₂ ht (Rat.cast_ne_zero.mpr hu)
    (Rat.cast_ne_zero.mpr hv) (by exact_mod_cast hn) (g.2 ℓ) hodd
  exact one_ne_zero (hnew.symm.trans h₀)

end AstraTwisted
#print axioms AstraTwisted.remaining_place
#print axioms AstraTwisted.real_positive
#print axioms AstraTwisted.even_at_companion
