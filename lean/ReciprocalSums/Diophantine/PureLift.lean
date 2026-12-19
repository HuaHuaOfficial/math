import ReciprocalSums.Diophantine.PureAction
import ReciprocalSums.KummerTheory.New

/-! Actual passage from a geometric q-torsion abscissa bound at
the chosen place to the square Frobenius action on the whole prime-to-q
module. The specialization is the same group homomorphism on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace ReciprocalSums.EllipticCurves.CM.RealSlope
open WeierstrassCurve ReciprocalSums.Diophantine.Division ReciprocalSums.Diophantine.Division.Kummer Good TateImage
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
variable {k : Type} [Field k] {ρ : ZI →+* k} {q : ℕ} [Fact q.Prime] [CharP k q]
  {β : AA} {u : k} {g : GI}

theorem residual_pair (hg : Residual q g ρ) :
    ∀ a : ZI, ρ ((g^2) • a) = iterateFrobenius k q 2 (ρ a) := by
  intro a
  rw [pow_two,mul_smul,hg,hg,iterateFrobenius_def,pow_two,pow_mul]

def onMark (σ : GI) {x : AA} (e : σ x=x) : Points x →+ Points x :=
  pointHom σ.toRingHom (m:=x) (n:=x) e

theorem onMark_x {σ : GI} {x : AA} (e : σ x=x) (P : Points x) :
    σ (xc P) = xc (onMark σ e P) := ReciprocalSums.ComplexMultiplication.Norm.galois_x e P

omit [Fact q.Prime] in
theorem carry_through {σ : GI} (hβ : σ β = β) {t : k →+* k} (hu : t u=u)
    (ht : ∀ a : ZI, ρ (σ • a) = t (ρ a)) {P : Points β} {Q : Points u}
    (h : Carries ρ P Q) :
    Carries ρ (onMark σ hβ P) (onPoints t hu Q) := by
  obtain ⟨v,hv,hr,rfl,rfl⟩ := h
  choose w hw hw' using fun i => lift_entry ((spec ρ (v i)).transfer (σ:=σ) t ht)
  have he : inc ρ ∘ w = σ.toRingHom ∘ (inc ρ ∘ v) := funext hw
  have he' : drop ρ ∘ w = t ∘ (drop ρ ∘ v) := funext hw'
  obtain ⟨h₁,h₂⟩ := project_map σ.toRingHom (u:=β) (v:=β) hβ hv
  obtain ⟨h₃,h₄⟩ := project_map t hu hr
  exact ⟨w,by rw [he];exact h₁,by rw [he'];exact h₃,
    by rw [he];exact h₂,by rw [he'];exact h₄⟩

variable [IsAlgClosed k]

theorem from_inverse (hq : 2<q) (hb : Clean ρ β) (hs : Sp ρ β u)
    (ht : ∀ P : Points β, P ≠ 0 → q • P = 0 → xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0) :
    ∃ e : iterateFrobenius k q 2 u = u,
      (∀ P : Points u, onPoints (iterateFrobenius k q 2) e P = q • P) ∨
      (∀ P : Points u, onPoints (iterateFrobenius k q 2) e P = -(q • P)) := by
  let x : store ρ := ⟨β,hb.1.good⟩
  let W : WeierstrassCurve (store ρ) := ⟨0,-(1+x),0,x,0⟩
  have he {K : Type} [Field K] (f : store ρ →+* K) : W.map f = E (f x) := by
    ext <;> simp [W,E,WeierstrassCurve.map]
  have hW : W.map (inc ρ) = E β := he _
  have hd : W.map (drop ρ) = E u := by rw [he, (spec ρ x).unique hs]
  have hΔ : (E u).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [discriminant,show (16:k) = 2^4 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Pure.two_ne k hq))
      (pow_ne_zero _ (hb.1.equiv hs))) (pow_ne_zero _ (hb.2.equiv (spSub (Sp.one ρ) hs)))
  have hΔ₀ : (W.map (inc ρ)).IsElliptic := by rw [hW];exact good_zero hb
  have hΔ₁ : (W.map (drop ρ)).IsElliptic := by rw [hd];exact hΔ
  have out : ∀ P : Points β, q • P = 0 → Out (inc ρ) P := by
    intro P hP
    by_cases hp : P=0
    · exact Or.inl hp
    right
    obtain ⟨hne,h⟩ := ht P hp hP
    intro h'
    obtain ⟨v,hv⟩ := as_range.mp h'
    have hu := hv.mul h
    rw [mul_inv_cancel₀ hne,mul_zero] at hu
    exact zero_ne_one (hu.unique (Sp.one ρ))
  have hres := residue (W:=W) (place (q:=q) ρ) hq (by rw [hW];exact out)
  rw [hd] at hres
  obtain ⟨c,hc,hp⟩ := hres
  exact Pure.action hq hc hp

def SignedAll (q : ℕ) (β : AA) (g : GI) (e : (g^2) β = β) : Prop :=
  (∀ (P : Points β) (n : ℕ), ¬q ∣ n → n • P = 0 →
    onMark (g^2) e P = q • P) ∨
  (∀ (P : Points β) (n : ℕ), ¬q ∣ n → n • P = 0 →
    onMark (g^2) e P = -(q • P))

theorem signed_lift (hq : 2<q) (hb : Clean ρ β) (hs : Sp ρ β u)
    (ht : ∀ P : Points β, P ≠ 0 → q • P = 0 → xc P ≠ 0 ∧ Sp ρ (xc P)⁻¹ 0)
    (hg : Residual q g ρ) (hfix : u^(q^2)=u → (g^2) β = β) :
    ∃ e : (g^2) β = β, SignedAll q β g e := by
  obtain ⟨hu,hh⟩ := from_inverse hq hb hs ht
  have e : (g^2) β = β := hfix hu
  obtain ⟨f,hf⟩ := old_group hq hb hs
  let G := onMark (g^2) e
  have H (P : Points β) : f (G P) = onPoints (iterateFrobenius k q 2) hu (f P) :=
    (hf _).unique (carry_through (σ:=g^2) e hu (residual_pair hg) (hf P))
  have eq (P Q : Points β) (n : ℕ) (hn : ¬q ∣ n) (hp : n • P = 0) (hq' : n • Q = 0)
      (ht' : f (G P) = f Q) : G P = Q := by
    apply sub_eq_zero.mp
    exact injects_old hq hb hs hf hn (by rw [smul_sub,←map_nsmul,hp,map_zero,hq',sub_zero])
      (by rw [map_sub,ht',sub_self])
  refine ⟨e,?_⟩
  rcases hh with h|h
  · left
    intro P n hn hp
    exact eq P (q • P) n hn hp (by rw [smul_comm n q,hp,smul_zero]) (by rw [H,h,map_nsmul])
  · right
    intro P n hn hp
    exact eq P (-(q • P)) n hn hp (by rw [smul_neg,smul_comm n q,hp,smul_zero,neg_zero])
      (by rw [H,h,map_neg,map_nsmul])

theorem SignedAll.x {e : (g^2) β = β} (h : SignedAll q β g e) (P : Points β)
    (n : ℕ) (hn : ¬q ∣ n) (hp : n • P = 0) :
    xc (onMark (g^2) e P) = xc (q • P) := by
  rcases h with h|h
  · rw [h P n hn hp]
  · rw [h P n hn hp,xc_neg]

end ReciprocalSums.EllipticCurves.CM.RealSlope
