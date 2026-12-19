import ReciprocalSums.Diophantine.Transfer

/-! One finite-quotient certificate, supplied from the
good prime, the two genuine descents and the matched point pair.
It retains the transverse zero even for noncanonical lifts. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open Evaluation Matrix
open scoped Classical

variable {J : Type*} [Group J] {χ : Quad ℚ} {m : ℚ}
    {D : Distribution χ J} {a : ℕ} {U : Axes (Geom m)}
    {c b : D.π.ker → Geom m} {g σ : D.π.ker}

structure Matches (D : Distribution χ J) (U : Axes (Geom m)) (a : ℕ)
    (c b : D.π.ker → Geom m) (x y : cutGroup χ) : Prop where
  transverse : ∀ j, ipoint U a (D.points U a b x j)=0
  reads : ∃ A B : M ℤ, ∀ j, Reads U a A B (D.points U a c x j) (D.points U a b y j)

variable {k : Type} [Field k] [IsAlgClosed k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ τ : Γ ℚ}
    {X Y Q Z : Geom m} {f : Geom m →+ fiber m ℓ k} {K p b₀ : ℕ} {ε : ℚ}

theorem matched (s : Sample K ε m) (d : RealBase m U χ τ) (aux : Counted U χ τ p a b₀ ℓ γ)
    (ha : 2≤a) (red : Reduction m ℓ ρ γ f)
    (hg : g.val.val=γ^2) (hσ : Inertia ρ σ.val.val)
    (h : Coupled ℓ f σ.val X Y) (hX : move m g.val X=X) (hY : move m g.val Y=Y)
    (hc : Descent X Q a D.π.ker c)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a D.π.ker b) :
    D.Matches U a c b g.val σ.val := by
  obtain ⟨A,B,hA⟩ := inert_coordinates s d aux ha red hg hσ h hX hY hc hb
  refine ⟨fun j => ?_,A,B,fun j => ?_⟩
  · unfold points
    rw [integral_spec U (terms_tors hb g.val j),terms_kernel]
    exact (hA (D.lift j)).1
  · apply (hA (D.lift j)).2
    · unfold points
      rw [integral_spec U (terms_tors hc g.val j),terms_kernel]
    · unfold points
      rw [integral_spec U (terms_tors hb σ.val j),terms_kernel]

end ReciprocalSums.EllipticCurves.Derivative.Distribution

/-! No divisibility of the arbitrary integral representatives
is lost in forming the transverse vanishing or in the common
two-way matrix comparison. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Matrix Inert
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet

variable {χ : Quad ℚ} {m : ℚ} {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    [∀ i, Fintype (J i)] {u : Ultrafilter I} {a : I → ℕ} {U : Axes (Geom m)}
    {Δ : ∀ i, Distribution χ (J i)} {C B : ∀ i, (Δ i).π.ker → Geom m}
    {R : Type*} [CommRing R] {x y : I → cutGroup χ}

theorem vanishing (ha : Tendsto a (u:Filter I) atTop) (d : ∀ i, J i → S)
    (h : ∀ i j, ipoint U (a i) ((Δ i).points U (a i) (B i) (x i) j)=0)
    (π : S →+* R) : chosen u Δ U a B d π x=0 := by
  funext r
  change π (transfer u Δ U a B d x r)=0
  suffices e : transfer u Δ U a B d x r=0 by rw [e,map_zero]
  apply vanishes (toU u (fun i => (Δ i).raw U (a i) (B i) (d i) (x i) r)) two_small ha
  intro i
  apply Finset.dvd_sum
  intro j _
  apply dvd_mul_of_dvd_right
  let v := (Δ i).points U (a i) (B i) (x i) j
  have he : ipoint U (a i) ((1:M ℤ) *ᵥ v)=(0:ℕ) • ipoint U (a i) v := by
    rw [one_mulVec,zero_smul]
    exact h i j
  have hd : (2:ℤ)^(a i) ∣ v r := by simpa using point_dvd he r
  simpa only [map_pow,map_ofNat,Int.coe_castRingHom] using map_dvd (Int.castRingHom S) hd

theorem transfer_pair (ha : Tendsto a (u:Filter I) atTop) (d : ∀ i, J i → S)
    (h : ∀ i, (Δ i).Matches U (a i) (C i) (B i) (x i) (y i))
    (π : S →+* R) (h₂ : IsUnit (2:R)) :
    chosen u Δ U a B d π x=0 ∧
    Factors (chosen u Δ U a C d π x) (chosen u Δ U a B d π y) ∧
    Factors (chosen u Δ U a B d π y) (chosen u Δ U a C d π x) := by
  refine ⟨vanishing ha d (fun i => (h i).transverse) π,?_⟩
  refine Reads.factors (U:=U) ha (fun _ => Finset.univ) d
    (fun i => (Δ i).points U (a i) (C i) (x i))
    (fun i => (Δ i).points U (a i) (B i) (y i)) ?_ π h₂
  intro i
  obtain ⟨A,M,hM⟩ := (h i).reads
  exact ⟨A,M,fun j _ => hM j⟩

end ReciprocalSums.EllipticCurves.Derivative.Distribution
