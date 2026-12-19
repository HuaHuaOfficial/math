import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic
import ReciprocalSums.PrincipalSeries.Sweep
import ReciprocalSums.Diophantine.EvaluationSheet
import ReciprocalSums.TateRepresentations.TateDetection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv


/-! A simultaneous left eigenline for the specialised finite coefficient
algebra, without assuming squarefreeness or simple roots. It is the
annihilator of the actual specialization ideal in the base change. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.Shore
open scoped Classical TensorProduct
local notation "O" => ℤ_[2]
variable {A : Type} [CommRing A]

theorem dyadic_linear [Algebra O A] (f : A →+ O) (a : O) (x : A) :
    f (a • x) = a • f x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  let z : ℕ := (PadicInt.toZModPow n a).val
  have hz : (2:O)^n ∣ a - (z:O) := by
    change ((2:ℕ):O)^n ∣ a - (z:O)
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨t,ht⟩ := hz
  have e : a = ((2^n : ℕ) : O) * t + (z:O) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact sub_eq_iff_eq_add.mp ht
  have h0 : ((2^n : ℕ) : ZMod (2^n)) = 0 := ZMod.natCast_self _
  rw [e]
  simp only [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,map_add,map_nsmul]
  simp only [nsmul_eq_mul,h0,zero_mul,zero_add]

theorem simple_vector [IsArtinianRing A] [IsNoetherianRing A]
    (p : Ideal A) (hp : p.IsPrime) : ∃ v : A, v ≠ 0 ∧ ∀ a ∈ p, a*v = 0 := by
  have hmin : p ∈ (Module.annihilator A A).minimalPrimes := by
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · rw [Module.annihilator_eq_bot.mpr inferInstance]
      exact bot_le
    · intro q hq hqp
      exact ((IsArtinianRing.isPrime_iff_isMaximal q).mp hq.1 |>.eq_of_le hp.ne_top hqp).ge
  have h := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A A hmin
  obtain ⟨v,hv⟩ := (isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp h)).2
  have he (a : A) : a ∈ p ↔ a * v = 0 := by
    rw [hv,Submodule.mem_colon_singleton,Submodule.mem_bot,smul_eq_mul]
  refine ⟨v,fun hz => hp.one_notMem ?_,fun a ha => (he a).mp ha⟩
  exact (he 1).mpr (by rw [hz,mul_zero])

variable [Algebra O A] {J k : Type} [Fintype J] [Field k] [Algebra O k]

theorem horizontal_weights (B : Module.Basis J O A) (q : A →ₐ[O] k) :
    ∃ β : J → k, β ≠ 0 ∧ ∀ (t : A) (f : A →+ O),
        ∑ j, β j * algebraMap O k (f (t * B j)) =
        q t * ∑ j, β j * algebraMap O k (f (B j)) := by
  let D := k ⊗[O] A
  let b := B.baseChange k
  let σ := q.liftEquiv O k A k
  letI : Module.Finite k D := Module.Finite.of_basis b
  letI : IsArtinianRing D := IsArtinianRing.of_finite k D
  letI : IsNoetherianRing D := IsNoetherianRing.of_finite k D
  obtain ⟨v,hv,h⟩ := simple_vector (RingHom.ker σ) (RingHom.ker_isPrime σ)
  let β : J → k := fun j => b.repr v j
  have eb : ∑ j, β j • ((1:k) ⊗ₜ[O] B j) = v := by
    simpa only [Module.Basis.baseChange_apply] using (B.baseChange k).sum_repr v
  have hβ : β ≠ 0 := by
    intro hz
    rw [hz] at eb
    exact hv (by simpa using eb.symm)
  refine ⟨β,hβ,?_⟩
  intro t f
  let g : Module.Dual O A := { f with map_smul' := dyadic_linear f }
  have he : (1 ⊗ₜ[O] t : k ⊗[O] A) * v = q t • v := by
    rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul]
    apply h _
    rw [RingHom.mem_ker,map_sub,AlgHom.commutes]
    simp [σ]
  rw [← eb, Finset.mul_sum] at he
  simp only [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at he
  have hc := congrArg (g.baseChange k) he
  rw [map_smul] at hc
  simp only [map_sum, map_smul, Module.Dual.baseChange_apply_tmul] at hc
  simp only [smul_eq_mul] at hc
  simp only [Algebra.smul_def, mul_one] at hc
  exact hc

end ReciprocalSums.DescentCohomology.Shore
end


/-! Every finite semilinear projection of a linear combination of the actual
strict rows is a matrix limit on the original cut group. Neither a topology
on the specialization field nor a continuity hypothesis on the projection
is used. Only actual representatives before taking the ultralimit are continuous. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Pass ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Braid ReciprocalSums.EllipticCurves.Tower
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ : Quad ℚ} {R I J : Type} {u : Ultrafilter I}

def staged (χ : Quad ℚ) (R : Type) (u : Ultrafilter I) :
    Submodule O (World χ I R → V O) where
  carrier := {f | ∀ v : R, ∃ g : I → cutGroup χ → V O, (∀ j, Continuous (g j)) ∧
      ∀ x : I → cutGroup χ, Tendsto (fun j => g j (x j)) (u : Filter I) (𝓝 (f (x, v)))}
  zero_mem' := by
    intro v
    exact ⟨fun _ _ => 0, fun _ => continuous_const, fun _ => tendsto_const_nhds⟩
  add_mem' := by
    intro f h hf hh v
    obtain ⟨g, hg, hg'⟩ := hf v
    obtain ⟨k, hk, hk'⟩ := hh v
    exact ⟨fun j x => g j x + k j x, fun j => (hg j).add (hk j),
      fun x => (hg' x).add (hk' x)⟩
  smul_mem' := by
    intro a f hf v
    obtain ⟨g, hg, hg'⟩ := hf v
    exact ⟨fun j x => a • g j x, fun j => (hg j).const_smul a,
      fun x => (hg' x).const_smul a⟩

section Actual
variable {m : ℚ} {n : ℕ} {p : Polynomial (Store n)}
    {ρ : Γ (cutField χ) →* (cutField χ).fixingSubgroup}
    (A : Anchor χ ρ) (i : AA ≃ₐ[cutField χ] Ω (cutField χ)) (U : Axes (Geom m))
    {F : cutField χ →+* ℚ_[2]} {t : I → ℕ} {S W : I → Γ (cutField χ) → ℕ}
    {N : I → Set (Γ (cutField χ))} {Z : I → Tape (m : cutField χ) p}

theorem reading_staged
    (hZ : ∀ᶠ j in (u : Filter I), Strict (m : cutField χ) (S j) (W j) (N j) F p (t j) (Z j)) :
    reading A i U u t Z ∈ staged χ (AdjoinRoot p) u := by
  intro v
  let d : I → cutGroup χ → V O := fun j x l =>
    (integral U (t j) (exportRow A i m (Z j) x v) l : O)
  have hd (j : I) (hj : Strict (m : cutField χ) (S j) (W j) (N j) F p (t j) (Z j)) :
      Continuous (d j) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hb : Continuous (fun y : cutGroup χ => A.pull y.val) :=
      A.cont.comp continuous_subtype_val
    have hv := hb.continuousAt (x := x) |>.eventually (hj.continuousAt v (A.pull x.val))
    apply tendsto_const_nhds.congr'
    filter_upwards [hv] with y hy
    have eq : exportRow A i m (Z j) y v = exportRow A i m (Z j) x v :=
      congrArg (abroad i m) hy
    dsimp only [Function.comp_apply, d]
    rw [eq]
  refine ⟨fun j => if Continuous (d j) then d j else (fun _ => 0), ?_, ?_⟩
  · intro j
    dsimp only
    split
    · assumption
    · exact continuous_const
  · intro x
    have hl : Tendsto (fun j => d j (x j)) (u : Filter I) (𝓝 (reading A i U u t Z (x, v))) :=
      tendsto_pi_nhds.mpr fun l => toU u _
    exact hl.congr' (hZ.mono fun j hj => by simp only [hd j hj,ite_true])

theorem span_staged {L : Type} {Y : L → I → Tape (m : cutField χ) p}
    (hY : ∀ᶠ j in (u : Filter I), ∀ l, Strict (m : cutField χ) (S j) (W j)
      (N j) F p (t j) (Y l j)) :
    Submodule.span O (Set.range (fun l => reading A i U u t (Y l))) ≤ staged χ (AdjoinRoot p) u := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, rfl⟩
  exact reading_staged A i U (hY.mono fun _ hj => hj l)
end Actual

theorem staged_project [Fintype J] {k : Type} [Field k] {f : World χ I R → V O}
    (hf : f ∈ staged χ R u) (π : O →+* k) (B : J → R)
    (L : (J → V O) →ₛₗ[π] V k) :
    MatrixLimit u π (fun x => L (fun j => f (x, B j))) := by
  let _ := pi_na (Fin 2) O
  let _ := pi_na J (V O)
  choose g hc hr using fun j => hf (B j)
  apply MatrixLimit.of_finite π (fun i x j => g j i x) L
    (fun i => continuous_pi fun j => hc j i) (fun a d => L.map_smulₛₗ a d)
  intro x
  exact congrArg L (tendsto_nhds_unique (toU u (fun i j => g j i (x i)))
    (tendsto_pi_nhds.mpr (fun j => hr j x)))

end ReciprocalSums.DescentCohomology.Shore
end


/-! Projection to the actual horizontal eigenline. An element of the strict
square kills boundary vectors also over the horizontal residue field. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ : Quad ℚ} {R I J : Type} [Fintype J] {u : Ultrafilter I}
    {m : ℚ} {U : Axes (Geom m)} {k : Type} [Field k]
    (ι : O →+* k) (β : J → k) (B : J → R)

def combine : (J → V O) →ₛₗ[ι] V k where
  toFun w l := ∑ j, β j * ι (w j l)
  map_add' := by
    intro x y
    funext l
    simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem combine_matrix (T : Matrix (Fin 2) (Fin 2) O) (w : J → V O) :
    combine ι β (fun j => T *ᵥ w j) = ι.mapMatrix T *ᵥ combine ι β w := by
  funext l
  change (∑ j, β j * ι ((T *ᵥ w j) l)) =
    ∑ t, (ι.mapMatrix T) l t * ∑ j, β j * ι (w j t)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingHom.mapMatrix_apply,
    Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def probeAt (f : World χ I R → V O) (x : I → cutGroup χ) : V k :=
  combine ι β (fun j => f (x,B j))

theorem probeAt_matrix {f : World χ I R → V O} (hf : f ∈ staged χ R u) :
    MatrixLimit u ι (probeAt ι β B f) :=
  staged_project hf ι B (combine ι β)

variable [CommRing R] [Algebra O R] {N : Set (I → cutGroup χ)}
    {lam0 : (I → cutGroup χ) → R} {ψ : (I → cutGroup χ) →* k}

def Weights (lam0 : (I → cutGroup χ) → R) (ψ : (I → cutGroup χ) →* k) :=
  ∀ (x : I → cutGroup χ) (f : R →+ O),
  ∑ j, β j * ι (f (lam0 x * B j)) = ψ x * ∑ j, β j * ι (f (B j))

theorem probeAt_cross {f : World χ I R → V O} (hf : f ∈ envelope U u lam0 N)
    (hβ : Weights ι β B lam0 ψ) :
    Cross (TateImage.twist ψ ι (TateImage.limit u (overCut U χ))) (probeAt ι β B f) := by
  intro x y
  have hv : combine ι β (fun j => f (y,lam0 x * B j)) =
      ψ x • combine ι β (fun j => f (y,B j)) := by
    funext l
    let g : R →+ O := AddMonoidHom.mk' (fun z => f (y,z) l)
      (fun a b => congrFun (hf.1 y a b) l)
    exact hβ x g
  have hrep : (fun j => f (x*y,B j)) = (fun j => f (x,B j)) +
      (fun j => (TateImage.limit u (overCut U χ) x) *ᵥ f (y, lam0 x * B j)) :=
    funext fun j => hf.2.1 x y (B j)
  unfold probeAt
  rw [hrep,map_add,combine_matrix,hv,TateImage.twist_apply,Matrix.smul_mulVec,Matrix.mulVec_smul]

theorem probeAt_vanishes {f : World χ I R → V O} (hf : f ∈ envelope U u lam0 N)
    (x : I → cutGroup χ) (hx : x ∈ N) : probeAt ι β B f x = 0 := by
  unfold probeAt
  rw [show (fun j => f (x,B j)) = 0 from funext fun j => hf.2.2 x hx _,map_zero]

theorem boundary_of_square (hm : m ≠ 0) (hl : m ≠ 1) (hi : Function.Injective ι)
    {z : (I → cutGroup χ) → V k} (x : I → cutGroup χ)
    (hψ : ψ (x*x) = -1) (hz : z (x*x) = 0)
    (h : Boundary (TateImage.twist ψ ι (TateImage.limit u (overCut U χ))) z) : z = 0 := by
  let T := TateImage.limit u (overCut U χ) (x*x)
  have hd : (T+1).det ≠ 0 := by
    intro hdet
    obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [Matrix.add_mulVec,Matrix.one_mulVec] at he
    exact hw (square_kernel U hm hl x w (eq_neg_of_add_eq_zero_left he))
  have hd' : (ι.mapMatrix (T+1)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun he => hd (hi (he.trans (map_zero ι).symm))
  obtain ⟨v,hv⟩ := h
  have e : ι.mapMatrix (T+1) *ᵥ v = 0 := by
    have he := hv (x*x)
    rw [hz,TateImage.twist_apply,hψ,Matrix.smul_mulVec,neg_one_smul] at he
    rw [map_add,map_one,Matrix.add_mulVec,Matrix.one_mulVec]
    exact neg_eq_iff_add_eq_zero.mp (sub_eq_zero.mp he.symm)
  have ev := Matrix.eq_zero_of_mulVec_eq_zero hd' e
  funext g
  rw [hv,ev,Matrix.mulVec_zero,sub_self]
  rfl

end ReciprocalSums.DescentCohomology.Shore
end

noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ : Quad ℚ} {R C I J E : Type} [Fintype J] {u : Ultrafilter I}
    {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    [CommRing R] [Algebra O R] {N : Set (I → cutGroup χ)}
    {lam0 : (I → cutGroup χ) → R} [CommMonoid E] [TopologicalSpace E] [T1Space E]
    [CommRing C] [IsLocalRing C] {n p : ℕ}

def TwoEntries {k : Type} [Field k] (z y : (I → cutGroup χ) → V k) : Prop :=
  ∃ (x w : I → cutGroup χ) (i j : Fin 2), z x i * y w j - z w j * y x i ≠ 0

theorem rank_pair {k : Type} [Field k] {z y : (I → cutGroup χ) → V k}
    (ht : TwoEntries z y) (a b : k) (h : (fun g => a • z g + b • y g) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨x,w,i,j,he⟩ := ht
  have hx : a * z x i + b * y x i = 0 := congrFun (congrFun h x) i
  have hw : a * z w j + b * y w j = 0 := congrFun (congrFun h w) j
  constructor
  · apply (mul_eq_zero.mp (show a * (z x i * y w j - z w j * y x i) = 0 from ?_)).resolve_right he
    linear_combination y w j * hx - y x i * hw
  · apply (mul_eq_zero.mp (show b * (z x i * y w j - z w j * y x i) = 0 from ?_)).resolve_right he
    linear_combination z x i * hw - z w j * hx

theorem strict_detector (d : RealBase m U χ τ) (hm : m ≠ 0) (hl : m ≠ 1)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) (b : I → ℕ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    (β : J → ResidueField C) (B : J → R)
    (hβ : Weights (coeffTo π) β B lam0 (weight θ φ))
    {f g : World χ I R → V O}
    (hf : f ∈ envelope U u lam0 N) (hg : g ∈ envelope U u lam0 N)
    (sf : f ∈ staged χ R u) (sg : g ∈ staged χ R u)
    (hhalf : ∃ x, x*x ∈ N ∧ weight θ φ (x*x) = -1)
    (hpiv : TwoEntries (probeAt (coeffTo π) β B f) (probeAt (coeffTo π) β B g)) :
    ∃ (q : I → ℕ) (γ : I → Γ ℚ),
      (∀ i, Auxiliary U χ τ p (ν i) (b i) (q i) (γ i)) ∧
      (∀ i, ∀ x : Geom m, (2^(ν i):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
      wedge (probeAt (coeffTo π) β B f (atSquare χ γ))
        (probeAt (coeffTo π) β B g (atSquare χ γ)) ≠ 0 := by
  refine d.detect_at_prime hp hχ u hν b π φ hc ha hr hζ
    (probeAt_cross _ _ _ hf hβ) (probeAt_cross _ _ _ hg hβ) ?_
    (probeAt_matrix _ _ _ sf) (probeAt_matrix _ _ _ sg)
  obtain ⟨x,hx,hψ⟩ := hhalf
  intro a c hac hb
  have eq := boundary_of_square (coeffTo π) (u:=u) (U:=U) hm hl (coeffTo_injective π)
    (z:=fun y => a • probeAt (coeffTo π) β B f y + c • probeAt (coeffTo π) β B g y)
    x hψ (by rw [probeAt_vanishes _ _ _ hf _ hx,probeAt_vanishes _ _ _ hg _ hx,
      smul_zero,smul_zero,add_zero]) hb
  obtain ⟨e₁,e₂⟩ := rank_pair hpiv a c eq
  exact hac.elim (fun h => h e₁) (fun h => h e₂)

end ReciprocalSums.DescentCohomology.Shore
end
