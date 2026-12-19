import ReciprocalSums.GaloisActions.CrossGVisible
import ReciprocalSums.DescentCohomology.CTAngle

/-! The nontrivial mod-eight anticyclotomic value and the residual
Tate determinant use one common Frobenius sequence. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Align
open NumberField Ideal MulAction Filter ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.TameRamification ReciprocalSums.OnePlace ReciprocalSums.Primary
open ReciprocalSums.EllipticCurves.TateImage (T Near near_one)
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Angle (Echo half blind inside slide square_fixed)
open ReciprocalSums.Selmer (Quad)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open scoped Classical Pointwise commutatorElement Topology
set_option autoImplicit false
set_option maxHeartbeats 1250000

private def U₄ : T := !![1,4;0,1]
private def L₄ : T := !![1,0;4,1]

private theorem escape_line (A : T) (ha : A.det≠0)
    (h : ∀ X Y : T, Near 2 X → X.det=1 → Near 2 Y → Y.det=1 →
      (A * X^2 * Y^2 - 1).det=0) : False := by
  have hu : Near 2 U₄ := by
    refine ⟨!![0,1;0,0],?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [U₄,Matrix.one_apply,smul_eq_mul]
  have hl : Near 2 L₄ := by
    refine ⟨!![0,0;1,0],?_⟩
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [L₄,Matrix.one_apply,smul_eq_mul]
  have hU : U₄.det=1 := by norm_num [U₄,Matrix.det_fin_two]
  have hL : L₄.det=1 := by norm_num [L₄,Matrix.det_fin_two]
  have hh := h 1 1 (near_one 2) Matrix.det_one (near_one 2) Matrix.det_one
  have hx := h U₄ 1 hu hU (near_one 2) Matrix.det_one
  have hy := h 1 L₄ (near_one 2) Matrix.det_one hl hL
  have hz := h U₄ L₄ hu hU hl hL
  norm_num [U₄,L₄,Matrix.det_fin_two,sq,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.one_apply] at hh hx hy hz
  have ht : A 0 1=0 := by
    apply mul_left_cancel₀ (show (8:ℤ_[2])≠0 by norm_num)
    linear_combination hh-hy
  have hf : A 0 0=0 := by
    apply mul_left_cancel₀ (show (64:ℤ_[2])≠0 by norm_num)
    linear_combination hx+hy-hz-hh
  exact ha (by rw [Matrix.det_fin_two,ht,hf,zero_mul,zero_mul,sub_zero])

private theorem escape_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ρ : G →* T} (hf : ReciprocalSums.EllipticCurves.TateImage.Full ρ) (hc : Continuous ρ)
    (A : T) (ha : A.det≠0) :
    ∃ u ∈ commutator G, ∃ v ∈ commutator G,
      (A * (ρ u)^2 * (ρ v)^2 - 1).det≠0 := by
  by_contra! h
  apply escape_line A ha
  intro X Y hx hd hy he
  obtain ⟨x,hx',rfl⟩ := hf X hx hd
  obtain ⟨y,hy',rfl⟩ := hf Y hy he
  have left (z) (hz : z ∈ commutator G) :
      (A * (ρ z)^2 * (ρ y)^2 - 1).det=0 := by
    have hk : IsClosed {g : G | (A * (ρ z)^2 * (ρ g)^2 - 1).det=0} :=
      isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const
    exact closure_minimal (fun g hg => h z hz g hg) hk hy'
  have hk : IsClosed {g : G | (A * (ρ g)^2 * (ρ y)^2 - 1).det=0} :=
    isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const
  exact closure_minimal (fun g hg => left g hg) hk hx'


variable {α β : ℚ} {V : Axes (Geom α β)} {Δ w t : ZI} {S : Finset ℕ}
    {θ : ReciprocalSums.Frobenius.base Δ →* ReciprocalSums.OnePlace.Dyadic} {d : ℕ} {χ : Quad ℚ}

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


private theorem preserve (hθ : Visible (ReciprocalSums.Frobenius.base Δ) S θ) (hw : w^2=Δ) (ht : t^4=2)
    {u : ReciprocalSums.Frobenius.base Δ} (hu : u ∈ commutator (ReciprocalSums.Frobenius.base Δ)) {x : ReciprocalSums.Frobenius.base Δ} (h : Echo Δ w t S x.val) :
    Echo Δ w t S (x*u^2).val ∧ θ (x*u^2)=θ x := by
  have h₀ : u.val ∈ ⁅ReciprocalSums.Frobenius.base Δ,ReciprocalSums.Frobenius.base Δ⁆ := project_comm (show ReciprocalSums.Frobenius.base Δ ≤ ReciprocalSums.Frobenius.base Δ from le_rfl) hu
  have hb := (⁅ReciprocalSums.Frobenius.base Δ,ReciprocalSums.Frobenius.base Δ⁆).pow_mem h₀ 2
  have hww : u.val^2 • w=w := comm_fix_root (x:=w) (L:=ReciprocalSums.Frobenius.base Δ) (by rw [hw]) hb
  have hwt : u.val^2 • t=t := by
    apply square_fixed
    apply comm_fix_root (L:=ReciprocalSums.Frobenius.base Δ) (x:=t^2) _ h₀
    rw [←pow_mul,show 2*2=4 by rfl,ht]
    exact fun a _ => i_nat a 2
  have hθu : θ (u^2)=1 := blind hθ _ (comm_le_kernel hb)
  refine ⟨⟨(half _).mul_mem h.stays (inside _ (comm_le_kernel hb)),?_,?_,?_⟩,
    by rw [map_mul,hθu,mul_one]⟩
  · change (x.val*u.val^2) • t= -t
    rw [mul_smul,hwt,h.tame]
  · change (x.val*u.val^2) • w= -w
    rw [mul_smul,hww,h.ramified]
  intro q hq y hy
  have hh : u.val^2 • y=y := comm_fix_root (x:=y) (L:=ReciprocalSums.Frobenius.base Δ)
    (by rw [hy]; exact fun a _ => i_nat a q) hb
  change (x.val*u.val^2) • y= -y
  rw [mul_smul,hh,h.flips q hq y hy]

theorem moved (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) (hbase : ReciprocalSums.Frobenius.base Δ=cutGroup χ)
    (hθ : Visible (ReciprocalSums.Frobenius.base Δ) S θ) (hw : w^2=Δ) (ht : t^4=2)
    (x : ReciprocalSums.Frobenius.base Δ) (h : Echo Δ w t S x.val) :
    ∃ τ : ReciprocalSums.Frobenius.base Δ, Echo Δ w t S τ.val ∧ (action V τ.val-1).det≠0 ∧ θ τ=θ x := by
  have full : ReciprocalSums.EllipticCurves.TateImage.Full ((action V).comp (ReciprocalSums.Frobenius.base Δ).subtype) := by
    rw [hbase]
    exact hf
  have ha : (action V x.val).det≠0 := by
    intro e
    have hh := congrArg Matrix.det (show action V x.val * action V x.val⁻¹ = 1 by
      rw [←map_mul,mul_inv_cancel,map_one])
    rw [Matrix.det_mul,e,zero_mul,Matrix.det_one] at hh
    exact zero_ne_one hh
  obtain ⟨u,hu,v,hv,hd⟩ := escape_closed full
    ((action_continuous V).comp continuous_subtype_val) _ ha
  obtain ⟨hx,h₁⟩ := preserve hθ hw ht hu h
  obtain ⟨hy,h₂⟩ := preserve hθ hw ht hv hx
  refine ⟨x*u^2*v^2,hy,?_,h₂.trans h₁⟩
  change (action V (x.val*u.val^2*v.val^2)-1).det≠0
  rw [map_mul,map_mul,map_pow,map_pow]
  exact hd

theorem rotation (h : RadicalFrame α β) (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) (hbase : ReciprocalSums.Frobenius.base Δ=cutGroup χ)
     (hθ : Visible (ReciprocalSums.Frobenius.base Δ) S θ) (c : GI) (hc : c ∉ ReciprocalSums.Frobenius.base Δ)
    (hd : d.Prime) (ho : ¬d∣2)
    (hΔ : Δ^2= -(d:ZI)) (hw : w^2=Δ) (ht : t^4=2) (hS : ∀ q ∈ S, Tested d q) :
    ∃ (p : ℕ → ℕ) (g u : ℕ → GI) (τ : GI),
      (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Echo Δ w t S (u i)) ∧
      Tendsto p atTop atTop ∧ Tendsto u atTop (𝓝 τ) ∧ Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ)) ∧
      (action V τ-1).det≠0 ∧ (action V τ).det=1 ∧
      ∃ v : ReciprocalSums.Frobenius.base Δ, v.val=τ ∧ shave 3 (θ v)=Multiplicative.ofAdd 4 := by
  obtain ⟨γ,hγ⟩ := simultaneous hd ho hΔ hw ht S hS
  obtain ⟨x,hx,hx'⟩ := slide hθ c hc hΔ hw ht hγ
  obtain ⟨δ,hδ,he,hθδ⟩ := moved hf hbase hθ hw ht x hx
  obtain ⟨p,g,j,τ,hp,hl,hj,hg⟩ := tendsto_frob δ.val
  let v : ℕ → ReciprocalSums.Frobenius.base Δ := fun i => δ^(2*j i+1)
  have ht₀ : τ ∈ ReciprocalSums.Frobenius.base Δ := ((ReciprocalSums.Frobenius.base Δ).isClosed_of_isOpen (base_open Δ)).mem_of_tendsto hj
    (Eventually.of_forall (fun i => (v i).property))
  let v₀ : ReciprocalSums.Frobenius.base Δ := ⟨τ,ht₀⟩
  have hv : Tendsto v atTop (𝓝 v₀) := tendsto_subtype_rng.mpr hj
  have hm : shave 3 (θ δ)=Multiplicative.ofAdd 4 := by
    rw [hθδ]
    apply Multiplicative.toAdd.injective
    change digits 3 (θ x).toAdd=4
    rw [hx',map_ofNat]
  have hs : ∀ i, shave 3 (θ (v i))=Multiplicative.ofAdd 4 := by
    intro i
    unfold v
    rw [map_pow,map_pow,hm,pow_succ,pow_mul]
    rw [show (Multiplicative.ofAdd (4 : ZMod (2^3)))^2=1 by
      change (4:ZMod (2^3))+4=0
      decide,one_pow,one_mul]
  have hv' : shave 3 (θ v₀)=Multiplicative.ofAdd 4 :=
    isClosed_singleton.mem_of_tendsto ((((shave_cont 3).comp hθ.1).tendsto v₀).comp hv)
      (Eventually.of_forall hs)
  refine ⟨p,g,fun i => δ.val^(2*j i+1),τ,fun i =>
    ⟨(hp i).1,(hp i).2.1,(hp i).2.2,hδ.odd _⟩,hl,hj,hg,
    ((action_continuous V).tendsto τ).comp hg,nonfixed V h _ he hj,?_,v₀,rfl,hv'⟩
  obtain ⟨z,_,hz,_,_,hh⟩ := restricted_limit (L:=⊤)
    (show IsOpen ((⊤ : Subgroup GI) : Set GI) from isOpen_univ)
    (fun i => (dyadicKernel ⊤).pow_mem hδ.stays.2.1 (2*j i+1)) hj hg
  rw [←hz]
  exact Triad.common_det V (h.pos.trans h.lt).ne' h.pos.ne' h.lt.ne' z (fun B _ _ _ φ hφ hi => (hh B φ hφ hi).1)

section Primary
variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {δ ω : A} [Fintype (ClassGroup A)] (e : A →+* ZI)

def Moving (V : Axes (Geom α β)) (δ ω : A) (S : Finset ℕ)
    (θ : ReciprocalSums.Frobenius.base (e δ) →* ReciprocalSums.OnePlace.Dyadic) : Prop :=
  let h := Fintype.card (ClassGroup A)
  let L := ReciprocalSums.Frobenius.base (e δ)
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (θ (v i))=Multiplicative.ofAdd 4) ∧
    (action V τ.val).det=1 ∧ (action V τ.val).trace≠2

theorem primes (h : RadicalFrame α β) (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V χ)) (hbase : ReciprocalSums.Frobenius.base (e δ)=cutGroup χ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q)
    {θ : ReciprocalSums.Frobenius.base (e δ) →* ReciprocalSums.OnePlace.Dyadic} (hθ : Visible (ReciprocalSums.Frobenius.base (e δ)) S θ)
    (c : GI) (hc : c ∉ ReciprocalSums.Frobenius.base (e δ)) :
    Moving e V δ ω S θ := by
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (e δ)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) 2
  obtain ⟨t,ht'⟩ := ZI_pow (p:=2) z
  have ht : t^4=2 := by rw [show 4=2*2 by rfl,pow_mul,ht',hz]
  have hΔ : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  obtain ⟨p,g,u,τ,hp,hp',hu,hg,hJ,hdet,h1,x,rfl,hx⟩ :=
    rotation h hf hbase hθ c hc hd (fun h => not_le_of_gt (by omega : 2<d)
      (Nat.le_of_dvd (by decide) h)) hΔ hw ht hS
  obtain ⟨α,hα,hN,hf⟩ := ReciprocalSums.DescentCohomology.Angle.prime_at e hd hm hd7 hδ hω hw ht hS hp hu hg
  let L := ReciprocalSums.Frobenius.base (e δ)
  let v : ℕ → L := fun i => if h : g i ∈ L then ⟨g i,h⟩ else 1
  have he : ∀ᶠ i in atTop, (v i).val=g i := by
    filter_upwards [ReciprocalSums.DescentCohomology.Angle.fixed_base hp hu hg] with i hi
    simp only [v,dite_eq_left (show g i ∈ L from hi)]
  have hv : Tendsto v atTop (𝓝 x) := tendsto_subtype_rng.mpr
    (hg.congr' (he.mono (fun i e => e.symm)))
  rw [det_sub_one_eq h1] at hdet
  refine ⟨α,p,g,x,v,hα,hN,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩,hp',
    ReciprocalSums.DescentCohomology.Angle.cyclo_limit hp hu hg,hf,hg,hJ,he,hv,hx,?_,h1,(sub_ne_zero.mp hdet).symm⟩
  have hy := (((shave_cont 3).comp hθ.1).tendsto x).comp hv
  exact (hy.eventually ((isOpen_discrete {shave 3 (θ x)}).mem_nhds (Set.mem_singleton _))).mono
    fun i hi => Eq.trans (show shave 3 (θ (v i))=shave 3 (θ x) from hi) hx

end Primary

theorem alignment {K : IntermediateField ℚ AA} {Hχ : Quad ℚ} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {H : Subgroup GI} {δ ω : 𝓞 K}
    (e : 𝓞 K →+* ZI) (heq : H=ReciprocalSums.Frobenius.base (e δ))
    (h : RadicalFrame α β) (hf : ReciprocalSums.EllipticCurves.TateImage.Full (overCut V Hχ)) (hbase : ReciprocalSums.Frobenius.base (e δ)=cutGroup Hχ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q)
    {φ : H →* ReciprocalSums.OnePlace.Dyadic} (hθ : Visible H S φ)
    (c : GI) (hc : c ∉ H) :
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  let L := H
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => action V (g i)) atTop (𝓝 (action V τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (φ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (φ (v i))=Multiplicative.ofAdd 4) ∧
    (action V τ.val).det=1 ∧ (action V τ.val).trace≠2 := by
  subst H
  exact primes e h hf hbase hd hm hd7 hδ hω hS hθ c hc

end ReciprocalSums.CrossPrime.Triad.Align
