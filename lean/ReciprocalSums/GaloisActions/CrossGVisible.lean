import ReciprocalSums.GaloisActions.CrossGDet
import ReciprocalSums.GaloisActions.CrossGMove
import ReciprocalSums.ComplexMultiplication.CMJoint

/-! Auxiliary primes and anticyclotomic visibility at the same specified
quadratic cut, with the Tate matrix of the original split cubic. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open NumberField IntermediateField Ideal MulAction Filter
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.TameRamification ReciprocalSums.OnePlace
open ReciprocalSums.Primary (PrimeAt prime_at cut_base)
open G5.CTSk ReciprocalSums.QuadraticOrders ReciprocalSums.RayClassGroups
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open scoped Classical Topology Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {α β : ℚ} {d : ℕ} {χ : Quad ℚ} {S : Finset ℕ}

private theorem nonfixed (V : Axes (Geom α β)) (h : RadicalFrame α β)
    (σ : GI) (hd : (action V σ-1).det≠0) {j : ℕ → ℕ} {τ : GI}
    (ho : Tendsto (fun i => σ^(2*j i+1)) atTop (𝓝 τ)) :
    (action V τ-1).det≠0 := by
  have hh := rho_fixed (h.pos.trans h.lt).ne' h.pos.ne' h.lt.ne'
  have ht : digitMat 1 (action V σ)=1 := by
    have e := matrix_equal V (matrix_spec V (rho α β) σ) (matrix_id V) 1
      (hh σ _ V.span.p2) (hh σ _ V.span.q2)
    rw [map_one] at e
    exact e
  obtain ⟨k,hk⟩ := odd_separation (action V σ) (by rw [ht,one_pow]) hd
  obtain ⟨i,hi⟩ := (ho.eventually (action_stable V k τ)).exists
  rw [map_pow] at hi
  intro he
  apply hk (j i)
  rw [digit_det,map_sub,hi,← map_sub,← digit_det,he,map_zero]

theorem plus_sequence (V : Axes (Geom α β)) (h : RadicalFrame α β)
    (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) {Δ w t : ZI} (hbase : ReciprocalSums.Frobenius.base Δ=cutGroup χ)
    (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI))
    (hw : w^2=Δ) (ht : t^4=2) (S : Finset ℕ) (hS : ∀ q ∈ S, Tested d q) :
    ∃ (p : ℕ → ℕ) (g u : ℕ → GI) (τ : GI),
      (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Signs Δ w t S (u i)) ∧
      Tendsto p atTop atTop ∧ Tendsto u atTop (𝓝 τ) ∧ Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ)) ∧
      (action V τ-1).det≠0 := by
  obtain ⟨γ,hγ⟩ := simultaneous hd ho hΔ hw ht S hS
  obtain ⟨δ,hδ,he⟩ := signs_moved hf hbase hw ht hγ
  obtain ⟨p,g,j,τ,hp,hl,hj,hg⟩ := tendsto_frob δ
  exact ⟨p,g,fun i => δ^(2*j i+1),τ,fun i =>
    ⟨(hp i).1,(hp i).2.1,(hp i).2.2,hδ.odd _⟩,hl,hj,hg,
      ((action_continuous V).tendsto τ).comp hg,nonfixed V h _ he hj⟩

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] {δ ω : A}

def MatrixFamily (V : Axes (Geom α β)) (e : A →+* ZI) (δ ω : A) (S : Finset ℕ) : Prop :=
  let h := Fintype.card (ClassGroup A)
  let L := ReciprocalSums.Frobenius.base (e δ)
  ∃ (ξ : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {ξ} ∧ Algebra.norm ℤ ξ=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ ξ h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    (∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ σ : L, σ.val ∈ OddInertia L → φ σ=1) →
        φ τ=1 ∧ Tendsto (fun i => φ (v i)) atTop (𝓝 1)) ∧
    let M := action V τ.val
    M.det=1 ∧ M.trace≠2 ∧ (M-1).det=2-M.trace ∧
      (2-M.trace)^2≠0 ∧
      Tendsto (fun i => (action V (g i)-1).det^2) atTop (𝓝 ((2-M.trace)^2))

theorem matrix_family (V : Axes (Geom α β)) (h : RadicalFrame α β)
    (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) (e : A →+* ZI)
    (hbase : ReciprocalSums.Frobenius.base (e δ)=cutGroup χ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q) :
    MatrixFamily V e δ ω S := by
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (e δ)
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) 2
  obtain ⟨t,ht'⟩ := ZI_pow (p:=2) v
  have ht : t^4=2 := by rw [show 4=2*2 by rfl,pow_mul,ht',hv]
  have hΔ : (e δ)^2= -(d:ZI) := by rw [← map_pow,hδ,map_neg,map_natCast]
  obtain ⟨p,g,u,τ,hp,hp',hu,hg,hJ,hdet⟩ :=
    plus_sequence V h hf hbase hd (fun h => not_le_of_gt (by omega : 2<d)
      (Nat.le_of_dvd (by decide) h)) hΔ hw ht S hS
  obtain ⟨ξ,hξ,hN,hpay⟩ := prime_at e hd hm hd7 hδ hω hw ht hS hp hu hg
  have hL : IsOpen (ReciprocalSums.Frobenius.base (e δ) : Set GI) := by
    let : TopologicalSpace ZI := ⊥
    let : DiscreteTopology ZI := ⟨rfl⟩
    let : ContinuousSMul GI ZI := integer_continuous
    exact stabilizer_isOpen GI (e δ)
  obtain ⟨x,v,hx,hv,hv',hlim⟩ := restricted_limit (u:=u)
    hL (fun i => (hp i).2.2.2.kernel) hu hg
  have hD : (action V x.val).det=1 := by
    apply ReciprocalSums.CrossPrime.Triad.common_det V (h.pos.trans h.lt).ne' h.pos.ne' h.lt.ne'
    intro B _ _ _ φ hφ hI
    exact (hlim B φ hφ hI).1
  have he := det_sub_one_eq hD
  have hn : (action V x.val-1).det≠0 := by rwa [hx]
  rw [he] at hn
  have hJ' : Tendsto (fun i => action V (g i)) atTop (𝓝 (action V x.val)) := by rwa [hx]
  refine ⟨ξ,p,g,x,v,hξ,hN,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩,hp',
    cyclo_limit hp hu hg,hpay,by rwa [hx],hJ',hv,hv',hlim,
    hD,(sub_ne_zero.mp hn).symm,he,pow_ne_zero _ hn,?_⟩
  rw [←he]
  have hm' : Continuous (fun M : Mat => M-1) := continuous_id.sub continuous_const
  exact ((hm'.matrix_det.pow 2).tendsto _).comp hJ'

def CutMatrix (V : Axes (Geom α β)) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let R := 𝓞 (cutField χ)
  ∃ δ ω : R, δ^2= -(d:R) ∧ 2*ω=1+δ ∧
    ReciprocalSums.Frobenius.base (algebraMap R ZI δ)=cutGroup χ ∧ MatrixFamily V (algebraMap R ZI) δ ω S

theorem visible_cut (V : Axes (Geom α β)) (h : RadicalFrame α β)
    (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (h7 : 7<d) (hs' : ReciprocalSums.CMCharacters.Selected d S) :
    CutMatrix V hχ S ∧ UniversalDirection (cutGroup χ) ∧
      ∃ θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic, Visible (cutGroup χ) S θ := by
  obtain ⟨a,b,ha,hb,ha4,hb4,hs⟩ := hs'
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨z,hz⟩ := cut_root hχ
  obtain ⟨r,w,_,hr,hw⟩ := integral_pair (by omega : d%4=3) hz
  let f := algebraMap (𝓞 (cutField χ)) ZI
  have he : (f r)^2= -(d:ZI) := by rw [←map_pow,hr,map_neg,map_natCast]
  have hw' : 2*f w=1+f r := by
    rw [show (2:ZI)=f 2 from (map_ofNat _ _).symm,←map_mul,hw,map_add,map_one]
  have hbase := cut_base hχ he
  refine ⟨⟨r,w,hr,hw,hbase,matrix_family V h hf f hbase hd hm h7 hr hw ?_⟩,
    cut_universal hχ hd (by omega),?_⟩
  · intro q hq
    obtain ⟨hp,ho,hqd,-⟩ := hs q hq
    exact ⟨hp,ho,hqd.ne⟩
  have hn := base_normal he
  have hm' : d%8=7 := by omega
  obtain ⟨A⟩ := one_side (δ:=f r) (cut_degree hχ) hd hm' hr hw rfl (by
    change cutField χ = fixedField (ReciprocalSums.Frobenius.base (f r))
    rw [show ReciprocalSums.Frobenius.base (f r)=cutGroup χ from hbase])
  obtain ⟨y,P⟩ := PrimaryPair.exists_pair hd hm' he hw' ha hb ha4 hb4
  rw [←show ReciprocalSums.Frobenius.base (f r)=cutGroup χ from hbase]
  refine ⟨A.character,A.visible P ?_⟩
  intro q hq
  obtain ⟨hp,ho,_,h'⟩ := hs q hq
  exact ⟨hp,ho,h'⟩


end ReciprocalSums.CrossPrime.Triad
