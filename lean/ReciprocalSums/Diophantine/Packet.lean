import ReciprocalSums.Diophantine.Cube

/-! Simultaneous comparison on all edges of a collection
of geometric cubes, with a single fixed choice of all descended
classes, before choosing weights, a height, or any test prime. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center TateImage Inert Filter Horizontal
open Evaluation Matrix _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {p : ℕ} {I N : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {Δ : ∀ i, Distribution χ (J i)} {v : I → N → Place χ}
    {P : I → Finset N → Geom m} {a : I → ℕ}

structure Packet (U : Axes (Geom m)) (a : I → ℕ) (Δ : ∀ i, Distribution χ (J i))
    (v : I → N → Place χ) (P : I → Finset N → Geom m) where
  Q : Finset N → I → Geom m
  C : Finset N → ∀ i, (Δ i).π.ker → Geom m
  descent : ∀ s i, Descent (derived (v i) (P i) s) (Q s i) (a i) (Δ i).π.ker (C s i)
  linked : ∀ s t, t∉s → ∀ i, Across (Δ i) U (a i) (v i t) (C s i) (C (insert t s) i)

theorem packet_exists {K : ℕ} {ε : ℚ} (sample : Sample K ε m) (base : RealBase m U χ τ)
    (ha : ∀ i, 2≤a i) (anti : ∀ i x, (Δ i).π x * (Δ i).π (reflect χ τ x)=1)
    (c : ∀ i, Cube U τ p (a i) (Δ i) (v i) (P i)) : Nonempty (Packet U a Δ v P) := by
  choose Q C hc using fun i => (c i).simultaneous sample base.toBase
  refine ⟨fun s i => Q i s,fun s i => C i s,fun s i => hc i s,?_⟩
  exact fun s t ht i => (c i).across sample base (ha i) (anti i) ht (hc i s) (hc i _)

variable [∀ i, Fintype (J i)] {u : Ultrafilter I} {R : Type*} [CommRing R] {n : ℕ}

def ram (v : I → N → Place χ) (t : N) (i : I) := (v i t).inertia
def frobs (v : I → N → Place χ) (t : N) (i : I) := (v i t).frob

def Packet.value (p : Packet U a Δ v P) (u : Ultrafilter I)
    (d : ∀ i, J i → S) (ξ : ArithmeticFiber n →+* R) (s : Finset N) :=
  chosen u Δ U a (p.C s) d (ringHeight ξ)

theorem Packet.local_comparison (p : Packet U a Δ v P) (ha : Tendsto a (u:Filter I) atTop)
    (d : ∀ i, J i → S) (ξ : ArithmeticFiber n →+* R)
    {s : Finset N} {t : N} (ht : t∉s) :
    let X := p.value u d ξ s
    let Y := p.value u d ξ (insert t s)
    let σ := ram v t
    let g := atSquare χ (frobs v t)
    X σ=0 ∧ Y g=0 ∧ Factors (X g) (Y σ) ∧ Factors (Y σ) (X g) := by
  refine ⟨vanishing ha d (fun i => (p.linked s t ht i).old) (ringHeight ξ),?_⟩
  exact transfer_pair ha d (fun i => (p.linked s t ht i).matched) (ringHeight ξ) (two_unit ξ)

end ReciprocalSums.EllipticCurves.Derivative
