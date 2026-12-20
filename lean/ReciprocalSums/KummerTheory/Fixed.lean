import ReciprocalSums.KummerTheory.PrimeTo
import ReciprocalSums.CMForms.CMFixed

/-! A single threshold for all orders prime to the residue characteristic.
Only the parameters of a finite family enter the exclusion; no torsion entry,
denominator, conductor, or auxiliary prime is chosen when taking the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Good ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
namespace ReciprocalSums.EllipticCurves.CM.RealSlope

def OldAt {k : Type} [Field k] (ρ : ZI →+* k) (q : ℕ) (β : AA) : Prop :=
  Clean ρ β ∧ ∀ g : GI, Inertia ρ g → ∃ h : g β = β,
    ∀ n : ℕ, ¬q ∣ n → ∀ P : Points β, n • P = 0 →
      onPoints g.toRingHom (m:=β) (n:=β) h P = P

theorem old_of_clean {q : ℕ} {k : Type} [Field k] [CharP k q] {ρ : ZI →+* k}
    {β : AA} (hq : 2 < q) (hb : Clean ρ β) (hf : ∀ g : GI, Inertia ρ g → g β = β) :
    OldAt ρ q β := by
  letI : Fact q.Prime := ⟨CharP.char_is_prime_of_two_le k q hq.le⟩
  exact ⟨hb, fun g hg => ⟨hf g hg,fun _ hn _ ht => fixed_old hq hb hg (hf g hg) hn ht⟩⟩

theorem initial_uniform (S : Finset AA) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ q : ℕ, B < q →
      ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k),
        ∀ β ∈ S, β ≠ 0 → β ≠ 1 → OldAt ρ q β := by
  obtain ⟨B,hB⟩ := ReciprocalSums.EllipticCurves.CM.initial S
  refine ⟨max 2 B,le_max_left _ _,?_⟩
  intro q hq k _ _ ρ β h hz ho
  obtain ⟨hq₂,hqB⟩ := max_lt_iff.mp hq
  obtain ⟨hf,hc⟩ := hB q hqB k ρ
  exact old_of_clean hq₂ (hc β h hz ho) (fun g hg => hf g hg β h)

end ReciprocalSums.EllipticCurves.CM.RealSlope

namespace ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.CM.RealSlope ReciprocalSums.EllipticCurves.Center.Receiver PeriodPair NumberField
variable {ι : AA →+* ℂ} {W : Type} [Fintype W] {P : W → PeriodPair}
  {a₀ b₀ : W → ℂ}

def ProtectedAll (T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)) (B : ℕ) : Prop :=
  ∀ q : ℕ, B < q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k), ∀ i,
    OldAt ρ q (T i).μ ∧
    ∀ g : GI, Inertia ρ g → ∃ h : g (T i).μ = (T i).μ,
      ∀ n : ℕ, ¬q ∣ n → ∀ t : grid (P i), n • (t:ℂ) ∈ (P i).lattice →
        onPoints g.toRingHom h ((T i).D.table ι (T i).eq t) = (T i).D.table ι (T i).eq t

theorem protect_all (T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)) :
    ∃ B : ℕ, 2 ≤ B ∧ ProtectedAll T B := by
  obtain ⟨B,hB,hS⟩ := initial_uniform (Finset.univ.image (fun i => (T i).μ))
  refine ⟨B,hB,?_⟩
  intro q hq k _ _ ρ i
  have h := hS q hq k ρ (T i).μ
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (T i).nz (T i).no
  refine ⟨h,?_⟩
  intro g hg
  obtain ⟨hμ,hg'⟩ := h.2 g hg
  refine ⟨hμ,?_⟩
  intro n hn t ht
  exact hg' n hn _ (((T i).D.order ι (T i).eq t n).mpr ht)

open ReciprocalSums.EllipticCurves.Center.Receiver.CM ReciprocalSums.QuadraticOrders
open scoped nonZeroDivisors
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p N : ℕ} [Fact p.Prime] {f : Form p N} {πN : A →+* ZMod N}

/-- Actual two marked horizontal axes, with one bound outside all old levels. -/
theorem horizontal_all (S : DyadicAt p πN) (o : Oriented A f)
    (hp : p%8=7) (R : W → (Ideal A)⁰) :
    ∃ a b : W → ℂ, (∀ i, Lambda.Axis o (R i).val (dyadic (1-S.ω)) (a i) ∧
      Lambda.Axis o (R i).val (dyadic S.ω) (b i)) ∧
    ∃ T : ∀ i, Frame embedding (Lambda.lat o (R i)) (a i) (b i),
    ∃ B : ℕ, 2 ≤ B ∧ ProtectedAll T B := by
  choose a b ha hb hc hd using fun i => Lambda.turn (o:=o) (S:=S) hp (R i)
  let T := fun i => Classical.choice (realize embedding (hc i) (hd i))
  exact ⟨a,b,fun i => ⟨ha i,hb i⟩,T,protect_all T⟩

end ReciprocalSums.ComplexMultiplication.Analytic
