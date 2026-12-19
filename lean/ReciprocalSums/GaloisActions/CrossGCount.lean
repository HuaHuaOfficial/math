import ReciprocalSums.GaloisActions.CrossGBase
import ReciprocalSums.LevelStructures.CrossKReduction
import ReciprocalSums.LevelStructures.CrossKSupport

/-! Exact rational order by descent from the actual fixed reduction.
The bound depends on the original cubic, not on a normalized twist. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius ReciprocalSums.TateModule WeierstrassCurve
open ReciprocalSums.Selmer (Γ Quad fixed_of_frobenius)
open ReciprocalSums.EllipticCurves.TateImage (RealConj muBar)
open ReciprocalSums.EllipticCurves.Inert (subfield from_base fixed in_fixed)
open G5.CTSk (act pointHom nonsingular)
open scoped Classical
variable {α β : ℚ} {n ℓ : ℕ} {χ : Quad ℚ} {τ g : Γ ℚ}

section Prime
variable [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ] {u v : ZMod ℓ}

theorem field_map (k : Type) [Field k] [CharP k ℓ] (u v : ZMod ℓ) :
    (E u v).map (subfield k) = E (subfield k u) (subfield k v) := by
  exact model_map (subfield k) rfl rfl

def field_point (k : Type) [Field k] [CharP k ℓ] (u v : ZMod ℓ) :
    Points u v →+ Series.Space k u v := pointHom (subfield k) (field_map k u v)

theorem field_inj (k : Type) [Field k] [CharP k ℓ] (u v : ZMod ℓ) :
    Function.Injective (field_point k u v) := by
  intro X Y h
  rw [←sub_eq_zero,←map_sub] at h
  rw [←sub_eq_zero]
  generalize X-Y=P at h ⊢
  cases P with
  | zero => rfl
  | some x y hx => exact False.elim (Affine.Point.some_ne_zero _ h)

theorem descend_fixed {P : Series.Space k u v} (hP : Series.power k u v P=P) :
    ∃ Q : Points u v, field_point k u v Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have he : x^ℓ=x ∧ y^ℓ=y := Affine.Point.some.inj hP
    obtain ⟨x',rfl⟩ := fixed_of_frobenius he.1
    obtain ⟨y',rfl⟩ := fixed_of_frobenius he.2
    exact ⟨.some x' y' ((nonsingular (subfield k) _ _ (field_map k u v)).mp h),rfl⟩

theorem fixed_points (k : Type) [Field k] [CharP k ℓ] (u v : ZMod ℓ) :
    Nat.card (fixed (Series.power k u v)) = Nat.card (Points u v) := by
  have hp (P : Points u v) : field_point k u v P ∈ fixed (Series.power k u v) := by
    rw [in_fixed]
    cases P with
    | zero => rfl
    | some x y h =>
      apply (Affine.Point.some.injEq ..).mpr
      exact ⟨from_base k x,from_base k y⟩
  let f : Points u v → fixed (Series.power k u v) := fun P => ⟨_,hp P⟩
  symm
  apply Nat.card_eq_of_bijective f
  refine ⟨fun _ _ h => field_inj k u v (congrArg Subtype.val h),?_⟩
  rintro ⟨P,hP⟩
  obtain ⟨Q,hQ⟩ := descend_fixed (in_fixed.mp hP)
  exact ⟨Q,Subtype.ext hQ⟩

theorem Reduction.prime_order {ρ : ZI →+* k} {F : Geom α β →+ fiber α β ℓ k}
    (hF : Reduction α β ℓ ρ g F) {P : Geom α β}
    (hf : act (stable α β) g P=P)
    (hn : (2^n:ℕ) • P≠0) (hz : (2^(n+1):ℕ) • P=0) :
    ∃ Q : Points (muBar α ℓ) (muBar β ℓ), addOrderOf Q=2^(n+1) := by
  obtain ⟨Q,hQ⟩ := descend_fixed ((hF.frobenius P).symm.trans (congrArg F hf))
  refine ⟨Q,addOrderOf_eq_prime_pow ?_ ?_⟩
  · intro he
    apply hn
    apply hF.special.inj_tors (n+1)
    · rw [smul_comm,hz,smul_zero]
    rw [map_nsmul,←hQ,←map_nsmul,he,map_zero]
  · apply field_inj k (muBar α ℓ) (muBar β ℓ)
    rw [map_nsmul,hQ,←map_nsmul,hz,map_zero,map_zero]

end Prime

def pointCount (α β : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : ℕ :=
  Nat.card (Points (muBar α ℓ) (muBar β ℓ))

structure Counted (U : Axes (Geom α β)) (χ : Quad ℚ) (τ : Γ ℚ)
    (p a L ℓ : ℕ) (g : Γ ℚ) : Prop extends Auxiliary U χ τ p a L ℓ g where
  good : letI : Fact ℓ.Prime := ⟨prime⟩; (E (muBar α ℓ) (muBar β ℓ)).Δ≠0
  exactOrder : letI : Fact ℓ.Prime := ⟨prime⟩
               ∃ Q : Points (muBar α ℓ) (muBar β ℓ), addOrderOf Q=2^a
  size : letI : Fact ℓ.Prime := ⟨prime⟩; 2^a ∣ pointCount α β ℓ
  traceDvd : letI : Fact ℓ.Prime := ⟨prime⟩; (2^a:ℤ) ∣ Series.pointTrace (E α β) ℓ
  traceEq : letI : Fact ℓ.Prime := ⟨prime⟩
            Series.pointTrace (E α β) ℓ = (ℓ:ℤ)+1-pointCount α β ℓ

theorem count_bound (ht : RealConj τ) (s : RadicalFrame α β) (n L : ℕ) :
    ∃ B : ℕ, ∀ {U : Axes (Geom α β)} {χ : Quad ℚ} {p ℓ : ℕ} {g : Γ ℚ},
      Auxiliary U χ τ p (n+1) B ℓ g → Counted U χ τ p (n+1) L ℓ g := by
  obtain ⟨P,hP,hn,hz⟩ := s.primitive ht n
  refine ⟨max L (max α.den (max β.den (Series.cover α β))),?_⟩
  intro U χ p ℓ g aux
  let _ : Fact ℓ.Prime := ⟨aux.prime⟩
  obtain ⟨hl,hb⟩ := max_lt_iff.mp aux.fresh
  obtain ⟨hα,hb⟩ := max_lt_iff.mp hb
  obtain ⟨hβ,hc⟩ := max_lt_iff.mp hb
  have ha := (s.pos.trans s.lt).ne'
  have hb := s.pos.ne'
  have hab := s.lt.ne'
  obtain ⟨hd,ht'⟩ := Series.away (p:=ℓ) ha hb hab
    (fun h => hc.not_ge (Nat.le_of_dvd (Series.cover_pos ha hb hab) h))
  obtain ⟨k,hk,hchar,halg,ρ,hr⟩ := ReciprocalSums.EllipticCurves.Good.choose_place aux.frob
  obtain ⟨F,hF⟩ := Triad.reduce ha hb hab hα hβ hd hr
  obtain ⟨Q,hQ⟩ := hF.prime_order ((close_action aux.close P hz).trans hP) hn hz
  have hs : 2^(n+1) ∣ pointCount α β ℓ := hQ ▸ addOrderOf_dvd_natCard Q
  have hm := dvd_trans (pow_dvd_pow 2 (Nat.le_succ (n+1))) aux.minus
  refine ⟨{ aux with fresh:=hl },hd,⟨Q,hQ⟩,hs,?_,congrArg Prod.fst ht'⟩
  rw [show Series.pointTrace (E α β) ℓ = (ℓ:ℤ)+1-pointCount α β ℓ from congrArg Prod.fst ht']
  exact dvd_sub (by exact_mod_cast hm) (by exact_mod_cast hs)

end ReciprocalSums.CrossPrime.Triad
