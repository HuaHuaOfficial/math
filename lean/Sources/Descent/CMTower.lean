import ReceiverPermutation
import ReceiverEuler

/-! Full dyadic levels with the actual level-cycle translations and
the residual Eisenstein depletion computation. Unconditional on a
sample; no elliptic nonvanishing or Galois identification is assumed. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraSelmer AstraQuadraticOrder NumberField PowerSeries
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {p N q K T : ℕ} {ε m : ℚ} {χ : Quad ℚ}
variable {L : Type} [Field L] [NumberField L] [Fact p.Prime] [Fact q.Prime]

namespace WithEis
variable (X : WithEis L p N q)

def Layer (b : ℕ → ℤ_[2]) (n : ℕ) : Prop :=
  ∃ D : Fibre X.S.e X.o n,
    Function.Injective (D.genuine X.πN X.R) ∧
    (∀ d : Disk (𝓞 L) n, ∃! z, D.Labeled X.πN (D.genuine X.πN X.R d) z) ∧
    (∀ c z, ∃ u, D.Labeled X.πN (D.genuine X.πN X.R (c,u)) z) ∧
    (∀ c u, Nonempty (ZMod N ≃+ (isogeny X.πN X.o (D.orbit (X.R.rep c).val u)).ker)) ∧
    (∀ c u z, Stable ((D.orbit (X.R.rep c).val u).map X.o.i.toAddMonoidHom) z ↔
      ∃ a : ℤ, ∃ y ∈ (X.f.lat 1).range, z = (a : ℂ) + (↑(2^(n+2):ℕ):ℂ)*y) ∧
    ∀ r ∈ tame N, ∃ (h : r ∣ N) (P : Split (𝓞 L) r),
      P.l=(ZMod.castHom h (ZMod r)).comp X.πN ∧
      (∃ σ, D.Translates X.πN X.R (RingHom.ker P.l) (b r) σ) ∧
      (∃ σ, D.Translates X.πN X.R (RingHom.ker P.r) (-b r) σ)

theorem layer {b : ℕ → ℤ_[2]} (hb : X.Marked b)
    (hu : ∀ x : 𝓞 L, IsUnit x → x=1 ∨ x= -1) (n : ℕ) : X.Layer b n := by
  obtain ⟨D⟩ := fibre_exists X.o X.S.e X.even n
  have hc (c) := (X.R.hN c).smaller X.even
  have hh (c) := Parameter.exists (o:=X.o) X.odd
    (Away.of_clean (hc c) X.S.e) (Away.of_clean (hc c) _)
  refine ⟨D,D.distinct X.πN X.R X.even hu,?_,?_,
    fun c u => exact_level X.πN X.o (D.cover X.πN X.even (X.R.hN c) u),
    fun c u => D.conductor (hc c) u,?_⟩
  · rintro ⟨c,u⟩
    obtain ⟨a,ha⟩ := hh c
    have hz : D.Labeled X.πN (D.genuine X.πN X.R (c,u)) (red n a-Dyadic.digit n u) :=
      ⟨_,u,_,hc c,ha,rfl,rfl⟩
    exact ⟨_,hz,fun _ h => D.unique X.πN hu h hz⟩
  · intro c z
    obtain ⟨a,ha⟩ := hh c
    exact D.labels_onto X.πN (hc c) ha z
  intro r hr
  letI : Fact r.Prime := ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1⟩
  obtain ⟨h,P,hp,hl,hr',_⟩ := hb r hr
  obtain ⟨σ,hσ,_⟩ := D.permute X.πN X.R (J:=Split.ideal P.l) hu X.even X.odd
    (clean_odd (tame_odd hr) P.l) hl
  obtain ⟨τ,hτ,_⟩ := D.permute X.πN X.R (J:=Split.ideal P.r) hu X.even X.odd
    (clean_odd (tame_odd hr) P.r) hr'
  exact ⟨h,P,hp,⟨σ,hσ⟩,⟨τ,hτ⟩⟩

def Tower : Prop :=
  ∃ b, X.Marked b ∧ (∀ n, X.Layer b n) ∧
    ∀ (k : Type) (_ : Field k) (_ : CharP k 2) (ρ : ℤ_[2] →+* k)
      (F G : PowerSeries k), constantCoeff F = ρ (-X.S.L) → constantCoeff G = ρ (-X.S.L) →
      order (depleteBoth ρ N b F G) =
        ↑(∑ r ∈ tame N, 4 * Dyadic.index (b r) : ℕ)

theorem tower (hu : ∀ x : 𝓞 L, IsUnit x → x=1 ∨ x= -1) : X.Tower := by
  obtain ⟨b,hb⟩ := X.marked hu
  exact ⟨b,hb,X.layer hb hu,fun _ _ _ ρ _ _ => order_deplete ρ hb⟩

end WithEis

theorem sample_tower (s : Sample K ε m) (T : ℕ)
    (hN : 0 < N) (hd : 2 ∣ N) (h₂ : q ≠ 2) (hn : q.Coprime N) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ)
      (c : CompanionData (T+q+4*N) m p χ),
      letI := cut_number_field c.2.2.2.2.1
      ∃ X : WithEis (cutField χ) p N q, X.Tower := by
  obtain ⟨p,hp,χ,c,h⟩ := sample_eis s T hN hd h₂ hn
  let := cut_number_field c.2.2.2.2.1
  let := quadratic_order (cut_degree c.2.2.2.2.1)
  obtain ⟨X⟩ := h
  have hm := c.2.1
  have hu := (cut_arithmetic hp.out (by omega) c.2.2.2.2.1).2
  exact ⟨p,hp,χ,c,X,X.tower hu⟩

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.WithEis.layer
#print axioms DotsCurve.Center.Receiver.CM.WithEis.tower
#print axioms DotsCurve.Center.Receiver.CM.sample_tower