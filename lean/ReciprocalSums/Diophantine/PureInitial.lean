import ReciprocalSums.Diophantine.PureLift

/-! Exclude collisions BEFORE choosing an auxiliary prime.
The same bound works for every prescribed marking, every place above
a larger inert prime, and every order prime to that prime. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.CM.RealSlope
open NumberField MulAction ReciprocalSums.Frobenius ReciprocalSums.Selmer Good TameLine TateImage
open scoped Classical

private theorem separate_at (x : AA) :
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      ∀ (g : GI) (u : k), Sp ρ x u → Sp ρ (g x) u → g x = x := by
  obtain ⟨n,z,hn,he⟩ := cleared x
  let D := (finite_faces z).toFinset.image (fun w => algebraMap ZI AA w / (n:AA) - x)
  obtain ⟨B,hB⟩ := finite_units D
  refine ⟨B,?_⟩
  intro q hq k _ _ ρ g u hx hy
  have hm : g x-x ∈ D := by
    refine Finset.mem_image.mpr ⟨g • z,(finite_faces z).mem_toFinset.mpr
      (mem_orbit_iff.mpr ⟨g,rfl⟩),?_⟩
    change g (algebraMap ZI AA z) / (n:AA) - x = _
    rw [←he,map_mul,map_natCast,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  by_contra h
  exact (hB q hq k ρ _ hm (sub_ne_zero.mpr h)).equiv (spSub hy hx) (sub_self _)

def NoCollision {k : Type} [Field k] (q : ℕ) (ρ : ZI →+* k) (x : AA) : Prop :=
  Clean ρ x ∧ ∀ g : GI, Residual q g ρ →
    ∀ u : k, Sp ρ x u → u^(q^2)=u → (g^2) x=x

theorem avoid_all (S : Finset AA) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
      ∀ x ∈ S, x ≠ 0 → x ≠ 1 → NoCollision q ρ x := by
  obtain ⟨A,hA⟩ := initial S
  choose b hb using separate_at
  refine ⟨max 2 (max A (S.sup b)),le_max_left _ _,?_⟩
  intro q hq k _ _ ρ x hx h0 h1
  obtain ⟨hq',hq''⟩ := max_lt_iff.mp hq
  obtain ⟨ha,hd⟩ := max_lt_iff.mp hq''
  let _ : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q hq'.le⟩
  refine ⟨(hA q ha k ρ).2 x hx h0 h1,?_⟩
  intro g hg u hu eu
  have hs := hu.transfer (σ:=g^2) (iterateFrobenius k q 2) (residual_pair hg)
  rw [iterateFrobenius_def,eu] at hs
  exact hb x q (lt_of_le_of_lt (Finset.le_sup (f:=b) hx) hd) k ρ _ _ hu hs

end ReciprocalSums.EllipticCurves.CM.RealSlope

namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.CM.RealSlope ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.Diophantine.Division PeriodPair
open scoped Classical

variable {L : PeriodPair} {a b : ℂ} {ι : AA →+* ℂ} {q : ℕ}
  {k : Type} [Field k] {ρ : ZI →+* k} [Fact q.Prime] [CharP k q] [IsAlgClosed k]
  (A : Frame ι L a b) {g : GI}

theorem square_signed (hq : 2<q) (hb : NoCollision q ρ A.μ) (hg : Residual q g ρ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    ∃ e : (g^2) A.μ = A.μ, SignedAll q A.μ g e := by
  obtain ⟨w,_,hs⟩ := hb.1.1
  exact signed_lift hq hb.1 hs (A.q_inverse hq hb.1 he hw hwL hi hn) hg (hb.2 g hg w hs)

theorem square_x (hq : 2<q) (hb : NoCollision q ρ A.μ) (hg : Residual q g ρ)
    {p u c n d : ℕ} {ω : ℂ} (he : d^2+p=4*u*c)
    (hw : ω^2+(d:ℂ)*ω+(u:ℂ)*c=0)
    (hwL : ∀ z∈L.lattice, (n:ℂ)*ω*z∈L.lattice)
    (hi : ¬IsSquare (-(p:ZMod q))) (hn : ¬q∣n) :
    (g^2) A.μ = A.μ ∧ ∀ (P : Points A.μ) (r : ℕ), ¬q ∣ r → r • P = 0 →
      (g^2) (xc P) = xc (q • P) := by
  obtain ⟨e,he'⟩ := A.square_signed hq hb hg he hw hwL hi hn
  exact ⟨e,fun P r hr hz => (onMark_x (σ:=g^2) e P).trans (he'.x P r hr hz)⟩

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
