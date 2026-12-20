import ReciprocalSums.LocalOperators.Metric
import ReciprocalSums.PrincipalSeries.Flare
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.GoingUp


/-! A real nonzero row survives some specialization. The quotient is cut
by the *actual* annihilator of the observed class, not a larger ideal
fixed before seeing the class. This prevents a high power of the horizontal
prime from silently annihilating every naive projection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ : Quad ℚ} {R I J k S : Type} [Fintype J] {u : Ultrafilter I}
    {m : ℚ} {U : Axes (Geom m)}
    [CommRing R] [Algebra O R] {N : Set (I → cutGroup χ)}
    {lam0 : (I → cutGroup χ) → R} [Field k] [Algebra O k]
    {f : World χ I R → V O}

theorem dyadic_reduce (hi : Function.Injective (algebraMap O k))
    {β : J → k} (hβ : β ≠ 0) (a : S → J → O)
    (h : ∀ x, ∑ j, β j * algebraMap O k (a x j) = 0) :
    ∃ b : J → O, b ≠ 0 ∧ ∀ x, ∑ j, b j * a x j = 0 := by
  let M := Submodule.span O (Set.range β)
  let b : J → M := fun j => ⟨β j,Submodule.subset_span ⟨j,rfl⟩⟩
  letI : Module.Finite O M := Module.Finite.span_of_finite O (Set.finite_range β)
  letI : Module.IsTorsionFree O k := Module.isTorsionFree_iff_smul_eq_zero.mpr (by
    intro c y he
    rw [Algebra.smul_def] at he
    exact (mul_eq_zero.mp he).imp_left fun hh => hi (hh.trans (map_zero _).symm))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hβ
  have hn : b j ≠ 0 := fun he => hj (congrArg Subtype.val he)
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero O hn
  refine ⟨fun i => ℓ (b i), fun hzero => hℓ (congrFun hzero j), ?_⟩
  intro x
  have hs : ∑ i, a x i • b i = (0:M) := by
    apply Subtype.ext
    change M.subtype (∑ i, a x i • b i) = 0
    rw [map_sum]
    simpa only [map_smul,Submodule.subtype_apply,Algebra.smul_def,b,mul_comm] using h x
  have he := congrArg ℓ hs
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,map_zero] using he

def discarded (hf : f ∈ envelope U u lam0 N) : Ideal R where
  carrier := {a | ∀ x : I → cutGroup χ, ∀ t, f (x,a*t) = 0}
  zero_mem' := by
    intro x t
    rw [zero_mul]
    have h := hf.1 x 0 0
    rw [add_zero] at h
    exact add_left_cancel (show f (x,0) + f (x,0) = f (x,0) + 0 by rw [← h, add_zero])
  add_mem' := by
    intro a b ha hb x t
    rw [add_mul,hf.1,ha x,hb x,add_zero]
  smul_mem' := by
    intro b a ha x t
    rw [smul_eq_mul,mul_comm b a,mul_assoc]
    exact ha x _

def FaithfulRow (f : World χ I R → V O) :=
  ∀ a : R, (∀ x : I → cutGroup χ, ∀ t, f (x,a*t) = 0) → a = 0

theorem survives (hi : Function.Injective (algebraMap O k))
    (hf : f ∈ envelope U u lam0 N) (htrue : FaithfulRow f)
    (B : Module.Basis J O R) {β : J → k} (hβ : β ≠ 0)
    (q : R →ₐ[O] k) (h : ∀ (t : R) (g : R →+ O), ∑ j, β j * algebraMap O k (g (t * B j)) =
      q t * ∑ j, β j * algebraMap O k (g (B j))) :
    probeAt (algebraMap O k) β B f ≠ 0 := by
  intro he
  let a := fun (w : World χ I R × Fin 2) (j : J) => f (w.1.1,w.1.2 * B j) w.2
  have hz : ∀ w, ∑ j, β j * algebraMap O k (a w j) = 0 := by
    rintro ⟨⟨x,t⟩,i⟩
    let g : R →+ O := AddMonoidHom.mk' (fun z => f (x,z) i)
      (fun z v => congrFun (hf.1 x z v) i)
    have h₀ : ∑ j, β j * algebraMap O k (g (B j)) = 0 := congrFun (congrFun he x) i
    exact (h t g).trans (by rw [h₀,mul_zero])
  obtain ⟨b,hb,hbz⟩ := dyadic_reduce hi hβ a hz
  have h0 : ∑ j, b j • B j = 0 := by
    apply htrue
    intro x t
    funext i
    let g : R →+ O := AddMonoidHom.mk' (fun z => f (x,z) i)
      (fun z v => congrFun (hf.1 x z v) i)
    change g ((∑ j, b j • B j) * t) = 0
    rw [mul_comm,Finset.mul_sum,map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hbz ((x,t),i))
    rw [mul_smul_comm,dyadic_linear,smul_eq_mul]
    rfl
  exact hb (funext (fun j => Fintype.linearIndependent_iff.mp B.linearIndependent b h0 j))


section Reduce
variable (hf : f ∈ envelope U u lam0 N)
def reduced (hf : f ∈ envelope U u lam0 N) : World χ I (R ⧸ discarded hf) → V O :=
  fun w => f (w.1, Classical.choose (Ideal.Quotient.mk_surjective w.2))

theorem reduces (x : I → cutGroup χ) (a : R) :
    reduced hf (x,Ideal.Quotient.mk (discarded hf) a) = f (x,a) := by
  let b := Classical.choose (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (discarded hf) a))
  have he : Ideal.Quotient.mk (discarded hf) b = Ideal.Quotient.mk (discarded hf) a :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (discarded hf) a))
  have h := Ideal.Quotient.eq.mp he
  have hz : f (x,(b-a)*1) = 0 := h x 1
  rw [mul_one] at hz
  change f (x,b) = _
  simpa only [sub_add_cancel,hz,zero_add] using hf.1 x (b-a) a

theorem reduced_true : FaithfulRow (reduced hf) := by
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro x t
  rw [← reduces hf, map_mul]
  exact ha x _

theorem reduced_envelope :
    reduced hf ∈ envelope U u (fun x => Ideal.Quotient.mk (discarded hf) (lam0 x)) N := by
  refine ⟨?_,?_,?_⟩
  · intro x a b
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [←map_add,reduces,reduces,reduces,hf.1]
  · intro x y a
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [←map_mul,reduces,reduces,reduces,hf.2.1]
  · intro x hx a
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [reduces,hf.2.2 _ hx]

theorem reduced_staged (hs : f ∈ staged χ R u) :
    reduced hf ∈ staged χ (R ⧸ discarded hf) u := by
  intro a
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,hg,hh⟩ := hs z
  exact ⟨g,hg,fun x => by rw [reduces]; exact hh x⟩

include hf in
theorem row_scale (x : I → cutGroup χ) (t : R) (c : O) :
    f (x,c • t) = c • f (x,t) := by
  funext i
  let g : R →+ O := AddMonoidHom.mk' (fun z => f (x,z) i)
    (fun z v => congrFun (hf.1 x z v) i)
  exact dyadic_linear g c t

theorem reduced_torsionFree :
    Module.IsTorsionFree O (R ⧸ discarded hf) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro c z hz
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  apply reduced_true hf
  intro x t
  apply (smul_eq_zero.mp (show c • reduced hf (x,z*t) = 0 from ?_)).resolve_left hc
  rw [← row_scale (reduced_envelope hf), ← smul_mul_assoc,hz,zero_mul]
  have h := (reduced_envelope hf).1 x 0 0
  rw [add_zero] at h
  exact add_left_cancel (show reduced hf (x,0)+reduced hf (x,0) = reduced hf (x,0)+0 by rw [← h,add_zero])

def SoleFibre (q : R →ₐ[O] k) := ∀ a, q a ≠ 0 → ∃ b : R, ∃ c : O, c ≠ 0 ∧ a*b=algebraMap O R c

theorem reduced_character (h₀ : f ≠ 0) (q : R →ₐ[O] k) (hQ : SoleFibre q) :
    ∃ q' : R ⧸ discarded hf →ₐ[O] k, ∀ z, q' (Ideal.Quotient.mk (discarded hf) z) = q z := by
  have hkill : ∀ a ∈ discarded hf, q a = 0 := by
    intro a ha
    by_contra hn
    obtain ⟨b,c,hc,he⟩ := hQ a hn
    apply h₀
    funext w
    rcases w with ⟨x,t⟩
    have hh : f (x,a*(b*t)) = 0 := ha x (b*t)
    rw [←mul_assoc,he,←Algebra.smul_def,row_scale hf] at hh
    exact (smul_eq_zero.mp hh).resolve_left hc
  exact ⟨Ideal.Quotient.liftₐ (discarded hf) q hkill,fun _ => rfl⟩
end Reduce


/-- Detecting all linear relations, not just zero measurements, is
essential to exclude coincidence with a single cyclic row. -/
def ReadsAt (q:R →ₐ[O] k) (f:World χ I R → V O) (z:(I→cutGroup χ)→V k) : Prop :=
  ∀ (x:I→cutGroup χ) (i j:Fin 2) (a b:R),
    (∀ t:R, f (x,a*t) i = f (x,b*t) j) → q a * z x i = q b * z x j

theorem projected_class [Module.Finite O R]
    (hi : Function.Injective (algebraMap O k)) (q : R →ₐ[O] k) (hQ : SoleFibre q)
    (hm : m ≠ 0) (hl : m ≠ 1)
    (hf : f ∈ envelope U u lam0 N) (hs : f ∈ staged χ R u) (h₀ : f ≠ 0)
    {ψ : (I → cutGroup χ) →* k} (hψ : ∀ x, q (lam0 x) = ψ x)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    ∃ z : (I → cutGroup χ) → V k, Cross (TateImage.twist ψ (algebraMap O k)
           (TateImage.limit u (overCut U χ))) z ∧
      MatrixLimit u (algebraMap O k) z ∧
      (∀ x ∈ N, z x = 0) ∧
      (∀ (x:I → cutGroup χ) (i:Fin 2), (∀ t, f (x,t) i = 0) → z x i = 0) ∧
      ReadsAt q f z ∧ ¬ Boundary (TateImage.twist ψ (algebraMap O k)
           (TateImage.limit u (overCut U χ))) z := by
  have ht := reduced_envelope hf
  have hu := reduced_staged hf hs
  let M := discarded hf
  letI : Module.Finite O (R ⧸ M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O M).toLinearMap Ideal.Quotient.mk_surjective
  letI : Module.IsTorsionFree O (R ⧸ M) := reduced_torsionFree hf
  let B := Module.Free.chooseBasis O (R ⧸ M)
  obtain ⟨z,hz'⟩ := reduced_character hf h₀ q hQ
  obtain ⟨β,hβ,hb⟩ := horizontal_weights B z
  have he : Weights (algebraMap O k) β B
      (fun x => Ideal.Quotient.mk (discarded hf) (lam0 x)) ψ := by
    intro x a
    rw [hb,hz',hψ]
  refine ⟨_, probeAt_cross _ _ _ ht he, probeAt_matrix _ _ _ hu,
    fun x h => probeAt_vanishes _ _ _ ht x h, ?_, ?_, ?_⟩
  · intro x i hx
    change ∑ j, β j * algebraMap O k (reduced hf (x,B j) i) = 0
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (B j)
    rw [←ha,reduces,hx,map_zero,mul_zero]
  · intro x i j a b hab
    let G : Fin 2 → (R ⧸ discarded hf) →+ O := fun l =>
      AddMonoidHom.mk' (fun t => reduced hf (x,t) l)
        (fun t v => congrFun (ht.1 x t v) l)
    let ρ := Ideal.Quotient.mk (discarded hf)
    change q a * ∑ r,β r * algebraMap O k (G i (B r)) =
      q b * ∑ r,β r * algebraMap O k (G j (B r))
    rw [← hz' a, ← hz' b, ← hb, ← hb]
    apply Finset.sum_congr rfl
    intro r _
    obtain ⟨t,ht'⟩ := Ideal.Quotient.mk_surjective (B r)
    rw [←ht',←map_mul,←map_mul]
    change β r * algebraMap O k (reduced hf (x,ρ (a*t)) i) =
      β r * algebraMap O k (reduced hf (x,ρ (b*t)) j)
    unfold ρ
    rw [reduces,reduces,hab]
  obtain ⟨x,hx,hhalf⟩ := hz
  intro h
  have hh : ψ (x*x) = -1 := by rw [←hψ,hhalf,map_neg,map_one]
  exact survives hi ht (reduced_true hf) B hβ z hb
    (boundary_of_square _ hm hl hi x hh (probeAt_vanishes _ _ _ ht _ hx) h)

end ReciprocalSums.DescentCohomology.Shore
end

/-! The actual raised lens is supported at the announced horizontal
prime, including all non-reduced thickenings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.DescentCohomology.Movement Filter ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear
open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Evaluation
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {n d : ℕ} {p : ArithmeticFiber n} (L : Lens p)
    {k : Type} [Field k]

theorem finite_multiple {R : Type} [CommRing R] [Algebra O R] [Module.Finite O R]
    (a : R) (ha : ∀ x : R, x * a = 0 → x = 0) :
    ∃ b : R, ∃ c : O, c ≠ 0 ∧ a*b = algebraMap O R c := by
  obtain ⟨g,hm,hg⟩ := Algebra.IsIntegral.isIntegral (R:=O) a
  obtain ⟨j,hj,he⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_non_zero_divisor_root_mem
    (f:=algebraMap O R) (fun {x} => ha x)
    (Ideal.subset_span (Set.mem_singleton a)) hm.ne_zero
    (show g.eval₂ (algebraMap O R) a = 0 from hg)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp he)
  exact ⟨b,g.coeff j,hj,hb.symm⟩

theorem same_character (hp : Prime p) (hd : 0 < d)
    (π : ArithmeticFiber n →+* k) (hπ : π p = 0) :
    letI := (coeffTo π).toAlgebra
    ∃ q : L.space d →ₐ[O] k, SoleFibre q ∧ ∀ f : Polynomial (Store n),
      q (AdjoinRoot.mk (L.raised d) f) =
        π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (f : PowerSeries (Store n))) := by
  letI := (coeffTo π).toAlgebra
  let ι : Polynomial (Store n) →+* ArithmeticFiber n :=
    (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)).comp Polynomial.coeToPowerSeries.ringHom
  have hι (f : Polynomial (Store n)) :
      p^d ∣ ι f ↔ AdjoinRoot.mk (L.raised d) f = 0 :=
    (L.reflect f d).trans AdjoinRoot.mk_eq_zero.symm
  have ho (a : ArithmeticFiber n) (ha : p ∣ a) : π a = 0 := by
    obtain ⟨b,rfl⟩ := ha
    rw [map_mul,hπ,zero_mul]
  let r : L.space d →+* k := Ideal.Quotient.lift (Ideal.span {L.raised d}) (π.comp ι)
    (fun f hf => ho _ ((dvd_pow_self p (by omega : d ≠ 0)).trans ((hι f).mpr
      (AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hf)))))
  have hr (f : Polynomial (Store n)) : r (AdjoinRoot.mk (L.raised d) f) = π (ι f) := rfl
  have hc (x : O) : r (algebraMap O (L.space d) x) = algebraMap O k x := by
    let z := AdjoinRoot.of (shift O n) x
    change r (AdjoinRoot.mk (L.raised d) (Polynomial.C z)) = coeffTo π x
    rw [hr]
    change π (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
      ((Polynomial.C z : Polynomial (Store n)) : PowerSeries (Store n))) = _
    rw [Polynomial.coe_C]
    rfl
  let q : L.space d →ₐ[O] k := ⟨r,hc⟩
  refine ⟨q,?_,fun f => hr f⟩
  obtain ⟨b⟩ := L.register d
  letI : Module.Finite O (L.space d) := Module.Finite.of_basis b
  obtain ⟨hdomain,_,_⟩ := fiber_arithmetic two_adic_irreducible n
  intro a ha
  apply finite_multiple a
  intro x h
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective a
  have hn : ¬ p ∣ ι g := fun he => ha (ho _ he)
  rw [← map_mul, ← hι, map_mul] at h
  exact (hι f).mp (hp.pow_dvd_of_dvd_mul_right d hn h)

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! Two genuine fibre classes from an excess of coherent rows.  No
simplicity of the thickening or freeness of the space of classes is
required.  The second row is chosen *after* projecting the first: a
whole integral column over the given lens, rather than just one
coefficient, is killed. Its value stays zero even if the annihilator
of the second row is different from the first. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "K" => ℚ_[2]
variable {χ : Quad ℚ} {R I J D k : Type} [Fintype J] [Fintype D] {u : Ultrafilter I}
    {m : ℚ} {U : Axes (Geom m)} {τ : Γ ℚ}
    [CommRing R] [Algebra O R] {N : Set (I → cutGroup χ)}
    {lam0 : (I → cutGroup χ) → R} [Field k] [Algebra O k]

theorem integer_independent {W : Type} {f : D → W → V O}
    (hli : LinearIndependent K (fun i => rational (f i))) : LinearIndependent O f := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc i
  have hzero : ∑ d, algebraMap O K (c d) • rational (f d) = 0 := by
    funext x j
    have h := congrArg (algebraMap O K) (congrFun (congrFun hc x) j)
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,rational,smul_eq_mul,map_sum,
      map_mul,map_zero] using h
  exact IsFractionRing.injective O K ((hli _ hzero i).trans (map_zero _).symm)

theorem kill_column (B : Module.Basis J O R) (f : D → World χ I R → V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u) (x : I → cutGroup χ) (j : Fin 2) :
    ∃ g ∈ envelope U u lam0 N, g ∈ staged χ R u ∧ g ≠ 0 ∧
      (∀ t : R, g (x,t) j = 0) ∧ g ∈ Submodule.span O (Set.range f) := by
  let a : D → J → O := fun d i => f d (x, B i) j
  have hdep : ¬LinearIndependent O a := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at hle
    exact hd.not_ge hle
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c,hc,d,hcd⟩ := hdep
  let g := ∑ d, c d • f d
  have hmem (M : Submodule O (World χ I R → V O)) (hM : ∀ i, f i ∈ M) : g ∈ M :=
    M.sum_mem fun i _ => M.smul_mem _ (hM i)
  have he := hmem _ hen
  refine ⟨g,he,hmem _ hs,?_,?_,hmem _ (fun i => Submodule.subset_span ⟨i,rfl⟩)⟩
  · exact fun h => hcd ((Fintype.linearIndependent_iff.mp (integer_independent hli)) _ h d)
  · have hz (i : J) : g (x,B i) j = 0 := by
      simpa only [a,g,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using congrFun hc i
    let w : R →+ O := AddMonoidHom.mk' (fun t => g (x,t) j)
      (fun t s => congrFun (he.1 x t s) j)
    intro t
    change w t = 0
    rw [←B.sum_repr t,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [dyadic_linear,show w (B i) = 0 from hz i,smul_zero]

theorem two_probes (B : Module.Basis J O R) (f : D → World χ I R → V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u)
    {w₀ : World χ I R → V O} (hw₀ : w₀ ∈ envelope U u lam0 N)
    (hws : w₀ ∈ staged χ R u) (hwn : w₀ ≠ 0)
    (hi : Function.Injective (algebraMap O k)) (q : R →ₐ[O] k) (hQ : SoleFibre q)
    (hm : m ≠ 0) (hl : m ≠ 1)
    {ψ : (I → cutGroup χ) →* k} (hψ : ∀ x, q (lam0 x) = ψ x)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    let T := TateImage.twist ψ (algebraMap O k) (TateImage.limit u (overCut U χ))
    ∃ z y : (I → cutGroup χ) → V k, Cross T z ∧ Cross T y ∧ Independent T z y ∧
      MatrixLimit u (algebraMap O k) z ∧ MatrixLimit u (algebraMap O k) y ∧
      (∀ x ∈ N, z x = 0 ∧ y x = 0) ∧ TwoEntries z y ∧
      ReadsAt q w₀ z ∧ (∃ g ∈ Submodule.span O (Set.range f), ReadsAt q g y) ∧
      (∀ (g:I→cutGroup χ) (i:Fin 2), (∀ t, w₀ (g,t) i = 0) → z g i = 0) := by
  letI : Module.Finite O R := Module.Finite.of_basis B
  obtain ⟨z,hz',hzm,hzN,hwz,hwr,hzn⟩ :=
    projected_class hi q hQ hm hl hw₀ hws hwn hψ hz
  have hz₁ : z ≠ 0 := by
    intro he
    apply hzn
    exact ⟨0,fun x => by rw [he,Matrix.mulVec_zero,sub_self];rfl⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hz₁
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hx
  obtain ⟨g,hg,hsg,hg₀,hcol,hgmem⟩ := kill_column B f hd hli hen hs x i
  obtain ⟨y,hy,hym,hyN,hky,hyr,hyn⟩ := projected_class hi q hQ hm hl hg hsg hg₀ hψ hz
  have hy₁ : y ≠ 0 := by
    intro he
    apply hyn
    exact ⟨0,fun x => by rw [he,Matrix.mulVec_zero,sub_self];rfl⟩
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hy₁
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have hh : TwoEntries z y := by
    refine ⟨x,w,i,j,?_⟩
    rw [hky x i hcol,mul_zero,sub_zero]
    exact mul_ne_zero hi' hj
  refine ⟨z,y,hz',hy,?_,hzm,hym,fun t ht => ⟨hzN t ht,hyN t ht⟩,hh,hwr,⟨g,hgmem,hyr⟩,hwz⟩
  obtain ⟨t,ht,hte⟩ := hz
  intro a b hc hb
  have ht' : ψ (t*t) = -1 := by rw [←hψ,hte,map_neg,map_one]
  have e0 := boundary_of_square (algebraMap O k) (u:=u) (U:=U) hm hl hi
    (z:=fun g => a • z g + b • y g) t ht'
    (by rw [hzN _ ht,hyN _ ht,smul_zero,smul_zero,add_zero]) hb
  obtain ⟨e₁,e₂⟩ := rank_pair hh a b e0
  exact hc.elim (fun h => h e₁) (fun h => h e₂)

variable {C E : Type} [CommRing C] [IsLocalRing C]
    [CommMonoid E] [TopologicalSpace E] [T1Space E] {n p : ℕ}

theorem detect_excess_on (B : Module.Basis J O R) (f : D → World χ I R → V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u)
    {w₀ : World χ I R → V O} (hw₀ : w₀ ∈ envelope U u lam0 N)
    (hws : w₀ ∈ staged χ R u) (hwn : w₀ ≠ 0)
    (d : RealBase m U χ τ) (hm : m ≠ 0) (hl : m ≠ 1)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    (q : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q)
    (hψ : ∀ x, q (lam0 x) = weight θ φ x)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    let T := representation u π U θ φ
    ∃ z y : (I → cutGroup χ) → V (ResidueField C), Cross T z ∧ Cross T y ∧ Independent T z y ∧
      MatrixLimit u (coeffTo π) z ∧ MatrixLimit u (coeffTo π) y ∧
      (∀ x ∈ N, z x = 0 ∧ y x = 0) ∧
      (letI := (coeffTo π).toAlgebra; ReadsAt q w₀ z ∧ ∃ g ∈ Submodule.span O (Set.range f), ReadsAt q g y) ∧
      (∀ (g:I→cutGroup χ) (i:Fin 2), (∀ t, w₀ (g,t) i = 0) → z g i = 0) ∧
      ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
      ∃ (l : I → ℕ) (γ : I → Γ ℚ),
        (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
        (∀ i, ∀ x : Geom m, (2^(ν i):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
        wedge (z (atSquare χ γ)) (y (atSquare χ γ)) ≠ 0 := by
  letI := (coeffTo π).toAlgebra
  obtain ⟨z,y,hz',hy,hi,mz,my,hN,_,hr₁,hr₂,hwz⟩ := two_probes B f hd hli hen hs hw₀ hws hwn
    (coeffTo_injective π) q hQ hm hl hψ hz
  exact ⟨z,y,hz',hy,hi,mz,my,hN,⟨hr₁,hr₂⟩,hwz,fun _ hv b =>
    d.detect_at_prime hp hχ u hv b π φ hc ha hr hζ hz' hy hi mz my⟩

theorem detect_excess (B : Module.Basis J O R) (f : D → World χ I R → V O)
    (hd : Fintype.card J < Fintype.card D)
    (hli : LinearIndependent K (fun i => rational (f i)))
    (hen : ∀ i, f i ∈ envelope U u lam0 N)
    (hs : ∀ i, f i ∈ staged χ R u)
    (d : RealBase m U χ τ) (hm : m ≠ 0) (hl : m ≠ 1)
    (hp : 0 < p) (hχ : Cuts (-(p:ℚ)) χ)
    (π : ArithmeticFiber n →+* ResidueField C)
    {θ : cutGroup χ →* E} (φ : (I → E) →* ResidueField C)
    (hc : Continuous θ) (ha : ∀ g, θ g*θ (reflect χ τ g)=1)
    {r : ℕ} (hr : r+2 ≤ n) (hζ : ∃ x, weight θ φ x = ζAt π ^ (2^r))
    (q : letI := (coeffTo π).toAlgebra; R →ₐ[O] ResidueField C)
    (hQ : letI := (coeffTo π).toAlgebra; SoleFibre q)
    (hψ : ∀ x, q (lam0 x) = weight θ φ x)
    (hz : ∃ x : I → cutGroup χ, x*x ∈ N ∧ lam0 (x*x) = -1) :
    let T := representation u π U θ φ
    ∃ z y : (I → cutGroup χ) → V (ResidueField C), Cross T z ∧ Cross T y ∧ Independent T z y ∧
      MatrixLimit u (coeffTo π) z ∧ MatrixLimit u (coeffTo π) y ∧
      (∀ x ∈ N, z x = 0 ∧ y x = 0) ∧
      ∀ ν : I → ℕ, Tendsto ν (u:Filter I) atTop → ∀ b : I → ℕ,
      ∃ (l : I → ℕ) (γ : I → Γ ℚ),
        (∀ i, Auxiliary U χ τ p (ν i) (b i) (l i) (γ i)) ∧
        (∀ i, ∀ x : Geom m, (2^(ν i):ℕ) • x=0 → act m (γ i ^ 2) x=x) ∧
        wedge (z (atSquare χ γ)) (y (atSquare χ γ)) ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) hd)
  obtain ⟨z,y,hz,hy,hi,mz,my,hN,_,_,h⟩ := detect_excess_on B f hd hli hen hs
    (hen i) (hs i) ((integer_independent hli).ne_zero i)
    d hm hl hp hχ π φ hc ha hr hζ q hQ hψ hz
  exact ⟨z,y,hz,hy,hi,mz,my,hN,h⟩

end ReciprocalSums.DescentCohomology.Shore
end
