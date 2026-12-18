import AstraTowerAligned
import AstraTamePrecision

/-!
# Conjugacy at finite cochain precision

The action has commutative coefficients. If it is trivial at one
element, a twisted cocycle vanishes there if and only if it vanishes
at any conjugate element.
-/
noncomputable section
namespace AstraTame
open PowerSeries AstraSelmer
variable {K : Type} [Field K] {n : ℕ} {P c : Γ K → PS} {σ τ a : Γ K}

theorem coeff_cancel {u v : PS} (hv : coeff 0 v=1)
    (h : ∀ i ≤ n, coeff i (u*v)=0) (i : ℕ) (hi : i ≤ n) : coeff i u=0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hu : X^i ∣ u := X_pow_dvd_iff.mpr (fun j hj => ih j hj (by omega))
    obtain ⟨w,hw⟩ := hu
    have hh := h i hi
    rw [hw,mul_assoc] at hh
    have e (z : PS) : coeff i (X^i*z)=coeff 0 z := by
      simpa only [zero_add] using coeff_X_pow_mul z i 0
    rw [e,mul0,hv,mul_one] at hh
    rw [hw,e,hh]

theorem act_conj (hp : ActTo n P) (he : σ*a=a*τ)
    (i : ℕ) (hi : i ≤ n) : coeff i (P σ)=coeff i (P τ) := by
  rw [←sub_eq_zero,←map_sub]
  apply coeff_cancel (hp.1 a) _ i hi
  intro j hj
  rw [sub_mul,map_sub,mul_comm (P τ),←(hp.2 j hj).2,←(hp.2 j hj).2,he,sub_self]

theorem coc_conj (hc : CocTo n P c) (he : σ*a=a*τ)
    (hp : ∀ i ≤ n, coeff i (P σ)=coeff i 1)
    (ht : ∀ i ≤ n, coeff i (c τ)=0) (i : ℕ) (hi : i ≤ n) :
    coeff i (c σ)=0 := by
  have h : coeff i (c (σ*a))=coeff i (c (a*τ)) := by rw [he]
  have hp' (j : ℕ) (hj : j ≤ i) := hp j (hj.trans hi)
  have ht' (j : ℕ) (hj : j ≤ i) : coeff j (c τ)=coeff j (0:PS) := by
    rw [ht j (hj.trans hi),map_zero]
  rw [(hc i hi).2,(hc i hi).2,map_add,map_add,coeff_right hp',mul_comm (P a),
    coeff_right ht',one_mul,zero_mul,map_zero,add_zero] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

variable {L M : Type} [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] [Algebra.IsAlgebraic K M]

theorem act_tower (hp : ActTo n P)
    (h : ∀ ρ, ∀ i ≤ n, coeff i (P (resGal (algebraMap K L) ρ))=coeff i 1)
    (σ : Γ M) (i : ℕ) (hi : i ≤ n) :
    coeff i (P (resGal (algebraMap K M) σ))=coeff i 1 := by
  obtain ⟨a,ha⟩ := tower_aligned K L M
  exact (act_conj hp (ha σ) i hi).trans (h _ i hi)

theorem coc_tower (hc : CocTo n P c)
    (hP : ∀ ρ, ∀ i ≤ n, coeff i (P (resGal (algebraMap K M) ρ))=coeff i 1)
    (h : ∀ ρ, ∀ i ≤ n, coeff i (c (resGal (algebraMap K L) ρ))=0)
    (σ : Γ M) (i : ℕ) (hi : i ≤ n) :
    coeff i (c (resGal (algebraMap K M) σ))=0 := by
  obtain ⟨a,ha⟩ := tower_aligned K L M
  exact coc_conj hc (ha σ) (hP σ) (h _) i hi

end AstraTame
#print axioms AstraTame.act_conj
#print axioms AstraTame.coc_conj
#print axioms AstraTame.act_tower
#print axioms AstraTame.coc_tower
