import ReciprocalSums.Diophantine.Packet

/-! When the new Hecke quotient is chosen after detection,
the old faces extend with literally the same division points and
descended cochains. There is no implicit reselection of an old class.
The newer-cube hypothesis only involves geometric points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center TateImage Inert Filter Horizontal
open Evaluation Matrix _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    {p : ℕ} {I N : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {Δ : ∀ i, Distribution χ (J i)} {v : I → N → Place χ}
    {P : I → Finset N → Geom m} {a : I → ℕ}

variable {M : Type*} {w : I → M → Place χ} {Y : I → Finset M → Geom m}
    {e : N ↪ M}

theorem indices_map (s : Finset N) {f₀ : N → Place χ} {f₁ : M → Place χ}
    (he : ∀ t, f₁ (e t)=f₀ t) : (indices f₁ (s.map e)).Perm (indices f₀ s) := by
  have hp : (s.map e).toList.Perm (s.toList.map e) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (s.nodup_toList.map e.injective)).mpr
    intro t
    simp
  have h := hp.map f₁
  rw [List.map_map,show f₁ ∘ e=f₀ from funext he] at h
  exact h

structure Preserves (e : N ↪ M) (v : I → N → Place χ) (P : I → Finset N → Geom m)
    (w : I → M → Place χ) (Y : I → Finset M → Geom m) : Prop where
  prime : ∀ i t, w i (e t)=v i t
  point : ∀ i s, Y i (s.map e)=P i s

theorem Preserves.old_point (h : Preserves e v P w Y) (i : I) (s : Finset N)
    (hay : AbelianAt χ (Y i (s.map e))) :
    derived (w i) (Y i) (s.map e)=derived (v i) (P i) s := by
  unfold derived
  rw [hay.permute (indices_map s (h.prime i)),h.point]

def Packet.Retains (y : Packet U a Δ w Y) (e : N ↪ M) (x : Packet U a Δ v P) : Prop :=
  ∀ s, y.Q (s.map e)=x.Q s ∧ y.C (s.map e)=x.C s

theorem Packet.extend {K : ℕ} {ε : ℚ} (sample : Sample K ε m) (base : RealBase m U χ τ)
    (ha : ∀ i, 2≤a i) (anti : ∀ i x, (Δ i).π x * (Δ i).π (reflect χ τ x)=1)
    (x : Packet U a Δ v P) (hh : Preserves e v P w Y)
    (c : ∀ i, Cube U τ p (a i) (Δ i) (w i) (Y i)) :
    ∃ y : Packet U a Δ w Y, y.Retains e x := by
  obtain ⟨z⟩ := packet_exists sample base ha anti c
  have lifts (s : Finset M) :
      ∃ (Q : I → Geom m) (C : ∀ i, (Δ i).π.ker → Geom m),
        (∀ i, Descent (derived (w i) (Y i) s) (Q i) (a i) (Δ i).π.ker (C i)) ∧
        ∀ t, t.map e=s → Q=x.Q t ∧ C=x.C t := by
    by_cases h : ∃ t, Finset.map e t=s
    · obtain ⟨t,rfl⟩ := h
      refine ⟨x.Q t,x.C t,?_,fun b hb => ?_⟩
      · intro i
        rw [hh.old_point i t ((c i).abel _)]
        exact x.descent t i
      · rw [Finset.map_injective e hb]
        exact ⟨rfl,rfl⟩
    · exact ⟨z.Q s,z.C s,z.descent s,fun t ht => (h ⟨t,ht⟩).elim⟩
  choose Q C hq hk using lifts
  refine ⟨⟨Q,C,hq,?_⟩,fun s => hk _ s rfl⟩
  exact fun s t ht i => (c i).across sample base (ha i) (anti i) ht (hq s i) (hq _ i)

end ReciprocalSums.EllipticCurves.Derivative
/-! For the fixed old finite face of a retained packet, the
old unscaled integral vector is read by the selected Frobenius row.
The singular coordinate of the enlarged geometric class has exactly
the same content. All old switched primes remain transverse. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Horizontal TateImage IsLocalRing Matrix
open Switch Switch.Cone Inert
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ} {p : ℕ}
    {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    {u : Ultrafilter I} {Δ : ∀ i, Distribution χ (J i)} {d : ∀ i, J i → S}
    [∀ i, Fintype (J i)]
    {A : Type} {B R : Type*} [Fintype A] [Fintype B] [CommRing R] [IsDomain R] [ValuationRing R]
    {n : ℕ} {N : Type*} [Fintype N] [DecidableEq N]


variable {L M : Type*} {v : I → L → Place χ} {P : I → Finset L → Geom m}
    {w : I → M → Place χ} {Y : I → Finset M → Geom m}
    {a b q : I → ℕ} {γ : I → Γ ℚ}
    {ξ : ArithmeticFiber n →+* R} {H : Matrix A N R} {o : Datum N R}
    {f : FiniteModel u (cutGroup χ) A B (stage U Δ d)}

structure Readout (o : Datum N R) (F : Matrix (Fin 2) N R) (t : V R) : Prop where
  rank : Function.Surjective (finiteEval (o.M.map (residue R)) (F.map (residue R)))
  finite : F *ᵥ o.y≠0
  singular : t≠0
  forward : Factors (F *ᵥ o.y) t
  backward : Factors t (F *ᵥ o.y)

theorem linked_reading (base : RealBase m U χ τ)
    (h : Compatible u d) (anti : ∀ i x, (Δ i).π x*(Δ i).π (reflect χ τ x)=1)
    (ha : Tendsto a (u:Filter I) atTop)
    (aux : ∀ i, Counted U χ τ p (a i) (b i) (q i) (γ i))
    {s : Finset L} {x : Packet U a Δ v P}
    (rep : Represents f ξ H o a (x.C s))
    {y : Packet U a Δ w Y} {e : L ↪ M} (ret : y.Retains e x)
    {t : M} (ht : t ∉ s.map e) (he : frobs w t=γ)
    (det : let F := evaluationRow f ξ H (atSquare χ γ)
      F *ᵥ o.y≠0 ∧ Function.Surjective (finiteEval (o.M.map (residue R)) (F.map (residue R)))) :
    let X := x.value u d ξ s
    let Z := y.value u d ξ (insert t (s.map e))
    let F := evaluationRow f ξ H (atSquare χ γ)
    X (ram w t)=0 ∧ Z (atSquare χ γ)=0 ∧ Readout o F (Z (ram w t)) := by
  have hr : y.value u d ξ (s.map e)=x.value u d ξ s := by
    unfold Packet.value
    rw [(ret s).2]
  have hloc := y.local_comparison ha d ξ ht
  dsimp only at hloc
  rw [he,hr] at hloc
  have hd : evaluationRow f ξ H (atSquare χ γ) *ᵥ o.y=x.value u d ξ s (atSquare χ γ) :=
    rep.finite base h anti ha aux
  obtain ⟨ho,hn,hf,hb⟩ := hloc
  rw [←hd] at hf hb
  refine ⟨ho,hn,det.2,det.1,?_,hf,hb⟩
  rintro h0
  obtain ⟨A,hA⟩ := hb
  apply det.1
  rw [←hA,h0,mulVec_zero]

end ReciprocalSums.EllipticCurves.Derivative.Distribution
