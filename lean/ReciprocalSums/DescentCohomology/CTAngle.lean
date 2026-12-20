import ReciprocalSums.DescentCohomology.CTBridge

/-!
# An anticyclotomic phase of exact valuation two

The dyadic kernel in the previous auxiliary-prime construction
is sufficient but stronger than the family of signs that we need.
We work with an actual subgroup of the rational absolute group.
It preserves the full cyclotomic tower and the old square tests
but can move in the anticyclotomic direction by four.  This is not
a replacement of a sequence of Frobenii by a formal variable.
-/
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Angle
open NumberField Ideal MulAction ReciprocalSums.EllipticCurves Filter ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols
open scoped Classical Pointwise commutatorElement Topology

variable {d K : ℕ} {m ε : ℚ} {Δ w t : ZI} {σ : GI} {S : Finset ℕ}
    {L : Subgroup GI}

def half (L : Subgroup GI) : Subgroup GI where
  carrier := {g | g ∈ L ∧ g ∈ dyadicKernel ⊤ ∧
    ∀ (x : ZI) (n : ℕ), L ≤ stabilizer GI (x^2) → x^2 ∣ (2:ZI)^n → g • x=x}
  one_mem' := ⟨L.one_mem,(dyadicKernel ⊤).one_mem,fun x _ _ _ => one_smul GI x⟩
  mul_mem' := by
    rintro g u ⟨h₀,h₁,h₂⟩ ⟨k₀,k₁,k₂⟩
    refine ⟨L.mul_mem h₀ k₀,(dyadicKernel ⊤).mul_mem h₁ k₁,fun x n hx h => ?_⟩
    rw [mul_smul,k₂ x n hx h,h₂ x n hx h]
  inv_mem' := by
    rintro g ⟨h₀,h₁,h₂⟩
    exact ⟨L.inv_mem h₀,(dyadicKernel ⊤).inv_mem h₁,fun x n hx h =>
      (stabilizer GI x).inv_mem (h₂ x n hx h)⟩

theorem inside (L : Subgroup GI) : dyadicKernel L ≤ half L := by
  intro g hg
  have hi : OddInertia L ⊆ OddInertia ⊤ := fun _ h => ⟨Subgroup.mem_top _,h.2⟩
  have hj : dyadicKernel L ≤ dyadicKernel ⊤ :=
    sup_le_sup (Subgroup.commutator_mono le_top le_top) (Subgroup.closure_mono hi)
  exact ⟨kernel_le_base _ hg,hj hg,fun _ _ hx h => kernel_square hx h hg⟩

theorem square_fixed {v : GI} {x : ZI} (h : v • (x^2)=x^2) : v^2 • x=x := by
  rw [i_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> simp only [sq,mul_smul,h,smul_neg,neg_neg]

theorem total_square {v : GI} (hv : v ∈ ⁅(⊤:Subgroup GI),(⊤:Subgroup GI)⁆) (h : v ∈ L) :
    v^2 ∈ half L :=
  ⟨L.pow_mem h 2,(dyadicKernel ⊤).pow_mem (comm_le_kernel hv) 2,fun _ _ e _ =>
    square_fixed (e h)⟩

structure Echo (Δ w t : ZI) (S : Finset ℕ) (g : GI) : Prop where
  stays : g ∈ half (base Δ)
  tame : g • t= -t
  ramified : g • w= -w
  flips : ∀ q ∈ S, ∀ x : ZI, x^2=(q:ZI) → g • x= -x

theorem Echo.odd (h : Echo Δ w t S σ) (j : ℕ) : Echo Δ w t S (σ^(2*j+1)) :=
  ⟨(half _).pow_mem h.stays _,odd_flip h.tame j,odd_flip h.ramified j,
   fun q hq x hx => odd_flip (h.flips q hq x hx) j⟩

variable {θ : base Δ →* ReciprocalSums.OnePlace.Dyadic}

theorem blind (hθ : Visible (base Δ) S θ) (x : base Δ) (h : x.val ∈ dyadicKernel (base Δ)) :
    θ x=1 := by
  obtain ⟨y,hy,e⟩ := kernel_character θ hθ.2.2.2.1 h
  rw [show x=y from Subtype.ext e.symm]
  exact hy

theorem slide (hθ : Visible (base Δ) S θ) (c : GI) (hc : c ∉ base Δ)
    (hΔ : Δ^2= -(d:ZI)) (hw : w^2=Δ) (ht : t^4=2)
    (h : ReciprocalSums.Frobenius.Signs Δ w t S σ) :
    ∃ v : base Δ, Echo Δ w t S v.val ∧ (θ v).toAdd=4 := by
  let : (base Δ).Normal := base_normal hΔ
  obtain ⟨u,hu⟩ := hθ.2.1 (Multiplicative.ofAdd (-1))
  let r := ReciprocalSums.RayClassGroups.adj (base Δ) c u * u⁻¹
  let b : base Δ := ⟨σ,kernel_le_base _ h.kernel⟩
  have hr : r.val ∈ ⁅(⊤:Subgroup GI),(⊤:Subgroup GI)⁆ := by
    change ⁅c,u.val⁆ ∈ ⁅(⊤:Subgroup GI),(⊤:Subgroup GI)⁆
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hb : θ b=1 := blind hθ b h.kernel
  have hu' : θ (ReciprocalSums.RayClassGroups.adj (base Δ) c u)=(θ u)⁻¹ := hθ.2.2.1 c hc u _ rfl
  have hx : r.val^2 ∈ half (base Δ) := total_square hr r.property
  have ha : r.val^2 • t=t := by
    apply square_fixed
    refine comm_fix_root (L:=⊤) (x:=t^2) ?_ hr
    rw [←pow_mul,show 2*2=4 by rfl,ht]
    intro g _
    change g • (2:ZI)=(2:ZI)
    simpa only [Nat.cast_ofNat] using i_nat g 2
  have hw' : r.val^2 • w=w := square_fixed (by rw [hw]; exact r.property)
  refine ⟨b*r^2,⟨(half (base Δ)).mul_mem (inside _ h.kernel) hx,?_,?_,?_⟩,?_⟩
  · change (σ*r.val^2) • t= -t
    rw [mul_smul,ha,h.tame]
  · change (σ*r.val^2) • w= -w
    rw [mul_smul,hw',h.ramified]
  · intro q hq x he
    have hf : r.val^2 • x=x :=
      square_fixed (by rw [he]; exact i_nat _ _)
    change (σ*r.val^2) • x= -x
    rw [mul_smul,hf,h.flips q hq x he]
  · rw [map_mul,hb,one_mul,map_pow,sq,show θ r=(θ u)⁻¹*(θ u)⁻¹ by
        unfold r; rw [map_mul,hu',map_inv],hu]
    change (-(-1:ℤ_[2]) + -(-1)) + (-(-1) + -(-1))=4
    norm_num

theorem move (s : Sample K ε m) (hθ : Visible (base Δ) S θ) (x : base Δ) (h : Echo Δ w t S x.val) :
    ∃ τ : base Δ, Echo Δ w t S τ.val ∧ (J_matrix s τ.val-1).det≠0 ∧ θ τ=θ x := by
  let H := base Δ ⊓ base t ⊓ base w
  have hd := finite_base Δ
  have ht := finite_base t
  have hw := finite_base w
  have : H.FiniteIndex := by unfold H;infer_instance
  obtain ⟨v,hv,_,he⟩ := move_at s H x.val 0
  have hb : v.val ∈ ⁅base Δ,base Δ⁆ :=
    project_comm (show H ≤ base Δ from fun _ e => e.1.1) hv
  have hwt : v.val • t=t := v.property.1.2
  have hww : v.val • w=w := v.property.2
  let f : base Δ := ⟨v.val,kernel_le_base _ (comm_le_kernel hb)⟩
  have hθf := blind hθ f (comm_le_kernel hb)
  refine ⟨x*f,⟨(half _).mul_mem h.stays (inside _ (comm_le_kernel hb)),?_,?_,?_⟩,
    he,by rw [map_mul,hθf,mul_one]⟩
  · change (x.val*v.val) • t= -t
    rw [mul_smul,hwt,h.tame]
  · change (x.val*v.val) • w= -w
    rw [mul_smul,hww,h.ramified]
  intro q hq y hx
  change (x.val*v.val) • y= -y
  have hh : v.val • y=y := comm_fix_root (x:=y) (L:=base Δ)
    (by rw [hx];exact fun a _ => i_nat a q) hb
  rw [mul_smul,hh,h.flips q hq y hx]

theorem rotation (s : Sample K ε m) (hθ : Visible (base Δ) S θ) (c : GI) (hc : c ∉ base Δ)
    (hd : d.Prime) (ho : ¬d∣2)
    (hΔ : Δ^2= -(d:ZI)) (hw : w^2=Δ) (ht : t^4=2) (hS : ∀ q ∈ S, Tested d q) :
    ∃ (p : ℕ → ℕ) (g u : ℕ → GI) (τ : GI),
      (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Echo Δ w t S (u i)) ∧
      Tendsto p atTop atTop ∧ Tendsto u atTop (𝓝 τ) ∧ Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
      (J_matrix s τ-1).det≠0 ∧ (J_matrix s τ).det=1 ∧
      ∃ v : base Δ, v.val=τ ∧ shave 3 (θ v)=Multiplicative.ofAdd 4 := by
  obtain ⟨γ,hγ⟩ := simultaneous hd ho hΔ hw ht S hS
  obtain ⟨x,hx,hx'⟩ := slide hθ c hc hΔ hw ht hγ
  obtain ⟨δ,hδ,he,hθδ⟩ := move s hθ x hx
  obtain ⟨p,g,j,τ,hp,hl,hj,hg⟩ := tendsto_frob δ.val
  let v : ℕ → base Δ := fun i => δ^(2*j i+1)
  have ht₀ : τ ∈ base Δ := ((base Δ).isClosed_of_isOpen (base_open Δ)).mem_of_tendsto hj
    (Eventually.of_forall (fun i => (v i).property))
  let v₀ : base Δ := ⟨τ,ht₀⟩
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
    ((J_continuous s).tendsto τ).comp hg,nonfixed_limit s _ he hj,?_,v₀,rfl,hv'⟩
  obtain ⟨z,_,hz,_,_,hh⟩ := restricted_limit (L:=⊤)
    (show IsOpen ((⊤ : Subgroup GI) : Set GI) from isOpen_univ)
    (fun i => (dyadicKernel ⊤).pow_mem hδ.stays.2.1 (2*j i+1)) hj hg
  rw [←hz]
  exact common_det s z (fun B _ _ _ φ hφ hi => (hh B φ hφ hi).1)

/- Project back down to the original PrimeAt.  The following
specialization retains the existing residue-field argument
(ReciprocalSums.Frobenius.InertiaCongruence, ReciprocalSums.Frobenius.InertiaBits and ReciprocalSums.QuadraticOrders.At);
the only changed hypotheses are the group-membership witnesses. -/
section Limits
variable {Δ w t : ZI} {τ : GI} {S : Finset ℕ}
  {p : ℕ → ℕ} {u g : ℕ → GI}
  (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Echo Δ w t S (u i))
  (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ))
include hp hu hg

theorem cyclo_limit (n : ℕ) : ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)] := by
  have hn : 0<(2:ℕ)^n := by positivity
  obtain ⟨z,hz⟩ := integral_unity hn
  filter_upwards [eventually_ge_atTop (2^n),same_residue hu hg z] with i h hz'
  have e := (hp i).2.2.2.stays.2.1
  exact (hp i).2.2.1.congruent hn
    (fun hd => not_le_of_gt (h.trans_lt (hp i).2.1) (Nat.le_of_dvd hn hd))
    hz (hz'.trans (kernel_unity n hz.pow_eq_one e))

theorem fixed_base : ∀ᶠ i in atTop, g i ∈ base Δ := by
  filter_upwards [same_residue hu hg Δ] with i h
  exact h.trans (hp i).2.2.2.stays.1

theorem fixed_dyadic_root {v : ZI} {m : ℕ}
    (hv : base Δ ≤ stabilizer GI (v^2)) (hd : v^2∣(2:ZI)^m) :
    ∀ᶠ i in atTop, g i • v = v := by
  filter_upwards [same_residue hu hg v] with i h
  exact h.trans ((hp i).2.2.2.stays.2.2 v m hv hd)

theorem flips_rational {q : ℕ} (hq : q ∈ S) (hn : 0<q) :
    ∀ᶠ i in atTop, ¬IsSquare (q : ZMod (p i)) := by
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) (q:ZI)
  filter_upwards [same_residue hu hg v,eventually_ge_atTop q,eventually_ge_atTop 2]
    with i h hq' h2
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨k,hk,hc,ρ,hρ⟩ := (hp i).2.2.1.field
  have ht : ¬p i∣2 := fun hd => not_le_of_gt
    (h2.trans_lt (hp i).2.1) (Nat.le_of_dvd (by decide) hd)
  refine nonsquare ρ hρ ht (h.trans ((hp i).2.2.2.flips q hq v hv)) ?_ ?_
  · rw [←map_pow,hv,map_natCast,map_natCast]
  exact fun e => not_le_of_gt (hq'.trans_lt (hp i).2.1)
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ (p i) _).mp e))

end Limits

section Bits
variable {d n : ℕ} {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] {δ α : A} (e : A →+* ZI)
variable {w t : ZI} {τ : GI} {S : Finset ℕ} {p : ℕ → ℕ} {u g : ℕ → GI}
  (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Echo (e δ) w t S (u i))
  (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ))
include hp hu hg

theorem selected_bits (hd : d.Prime) (hδ : δ^2= -(d:A)) (hw : w^2=e δ)
    (ht : t^4=2) (hn : Algebra.norm ℤ α=2^n) (hS : ∀ q ∈ S, Tested d q) :
    ∀ᶠ i in atTop, ∃ f : A →+* ZMod (p i), LiesAbove e f (g i) ∧
      ¬IsSquare (f δ) ∧ IsSquare (f α) ∧
      (∃ a : ZMod (p i), a^2=2 ∧ ¬IsSquare a) ∧ ∀ q ∈ S, ¬IsSquare (q:ZMod (p i)) := by
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) (e α)
  have hfv : base (e δ) ≤ stabilizer GI (v^2) := by
    rw [hv]
    exact fun σ hσ => base_action e hd hδ σ hσ α
  have hvd : v^2∣(2:ZI)^n := by
    rw [hv,←map_ofNat e 2,←map_pow]
    exact map_dvd e (divides_two hn)
  have hall : ∀ᶠ i in atTop, ∀ q ∈ S, ¬IsSquare (q:ZMod (p i)) :=
    (eventually_all_finset S).mpr (fun q hq => flips_rational hp hu hg hq (hS q hq).1.pos)
  filter_upwards [hall,fixed_base hp hu hg,fixed_dyadic_root hp hu hg hfv hvd,
    same_residue hu hg w,same_residue hu hg t,eventually_ge_atTop d,eventually_ge_atTop 2]
    with i hq hb hv' hw' ht' hd' h2
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨k,hk,hc,ρ,hρ⟩ := (hp i).2.2.1.field
  obtain ⟨f,hf⟩ := fixed_ring ρ hρ e (base_action e hd hδ _ hb)
  have hpd : ¬p i∣d := fun h => not_le_of_gt
    (hd'.trans_lt (hp i).2.1) (Nat.le_of_dvd hd.pos h)
  have hp2 : ¬p i∣2 := fun h => not_le_of_gt
    (h2.trans_lt (hp i).2.1) (Nat.le_of_dvd (by decide) h)
  refine ⟨f,⟨k,hk,hc,ρ,hρ,hf⟩,nonsquare ρ hρ hp2 (hw'.trans (hp i).2.2.2.ramified) ?_ ?_,
    fixed_square ρ hρ hv' ?_,quartic_bit ρ hρ hp2 ht (ht'.trans (hp i).2.2.2.tame),hq⟩
  · rw [hf,←map_pow,hw]
  · intro h
    have he := congrArg f hδ
    rw [map_pow,h,zero_pow (by decide : 2≠0),map_neg,map_natCast,eq_neg_iff_add_eq_zero,
      zero_add] at he
    exact hpd ((CharP.cast_eq_zero_iff _ (p i) d).mp he)
  · rw [hf,←map_pow,hv]

end Bits

section Primary
variable {d : ℕ} {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {δ ω : A} {S : Finset ℕ}
variable [Fintype (ClassGroup A)] {w t : ZI} {τ : GI}
    {p : ℕ → ℕ} {u g : ℕ → GI} (e : A →+* ZI)

theorem prime_at (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ)
    (hw : w^2=e δ) (ht : t^4=2) (hS : ∀ q ∈ S, Tested d q)
    (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Echo (e δ) w t S (u i))
    (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ)) :
    let h := Fintype.card (ClassGroup A)
    ∃ α : A, dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
      ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A), PrimeAt e δ α h S (g i) f x := by
  obtain ⟨α,b,hα,hn,ha,he,hao,hbo⟩ := generator hd (by omega) hδ hω
  refine ⟨α,hα,hn,?_⟩
  filter_upwards [selected_bits e hp hu hg hd hδ hw ht hn hS,cyclo_limit hp hu hg 3,
    fixed_base hp hu hg] with i hi hr hb
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨f,hl,hd',ha',⟨z,hz,hz'⟩,hs⟩ := hi
  have hr8 : p i%8=1 := hr
  obtain ⟨ho,x,hx,_⟩ := powered_place hd hδ hω f
  obtain ⟨y,hy,hyN,hy8,hys⟩ :=
    primary_power hd hm hd7 hδ hω hr8 ho hn ha he hao hbo hd' ha' hx
  exact ⟨this,f,y,hl,base_action e hd hδ _ hb,(hp i).1,hr8,ho,hy,hyN,hy8,hys,hd',ha',
    quartic hr8 hz hz',⟨z,hz,hz'⟩,ratio_two hr8 ho hn hz hz' ha',hs,
    fun q hq _ hy => ratio_norm ho hy (hs q hq)⟩


def Moving (s : Sample K ε m) (δ ω : A) (S : Finset ℕ)
    (θ : base (e δ) →* ReciprocalSums.OnePlace.Dyadic) : Prop :=
  let h := Fintype.card (ClassGroup A)
  let L := base (e δ)
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧
    (∀ᶠ i in atTop, shave 3 (θ (v i))=Multiplicative.ofAdd 4) ∧
    (J_matrix s τ.val).det=1 ∧ (J_matrix s τ.val).trace≠2

theorem primes (s : Sample K ε m) (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:A)) (hω : 2*ω=1+δ) (hS : ∀ q ∈ S, Tested d q)
    {θ : base (e δ) →* ReciprocalSums.OnePlace.Dyadic} (hθ : Visible (base (e δ)) S θ)
    (c : GI) (hc : c ∉ base (e δ)) :
    Moving e s δ ω S θ := by
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (e δ)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) 2
  obtain ⟨t,ht'⟩ := ZI_pow (p:=2) z
  have ht : t^4=2 := by rw [show 4=2*2 by rfl,pow_mul,ht',hz]
  have hΔ : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  obtain ⟨p,g,u,τ,hp,hp',hu,hg,hJ,hdet,h1,x,rfl,hx⟩ :=
    rotation s hθ c hc hd (fun h => not_le_of_gt (by omega : 2<d)
      (Nat.le_of_dvd (by decide) h)) hΔ hw ht hS
  obtain ⟨α,hα,hN,hf⟩ := prime_at e hd hm hd7 hδ hω hw ht hS hp hu hg
  let L := base (e δ)
  let v : ℕ → L := fun i => if h : g i ∈ L then ⟨g i,h⟩ else 1
  have he : ∀ᶠ i in atTop, (v i).val=g i := by
    filter_upwards [fixed_base hp hu hg] with i hi
    simp only [v,dite_eq_left (show g i ∈ L from hi)]
  have hv : Tendsto v atTop (𝓝 x) := tendsto_subtype_rng.mpr
    (hg.congr' (he.mono (fun i e => e.symm)))
  rw [det_sub_one_eq h1] at hdet
  refine ⟨α,p,g,x,v,hα,hN,fun i => ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩,hp',
    cyclo_limit hp hu hg,hf,hg,hJ,he,hv,hx,?_,h1,(sub_ne_zero.mp hdet).symm⟩
  have hy := (((shave_cont 3).comp hθ.1).tendsto x).comp hv
  exact (hy.eventually ((isOpen_discrete {shave 3 (θ x)}).mem_nhds (Set.mem_singleton _))).mono
    fun i hi => Eq.trans (show shave 3 (θ (v i))=shave 3 (θ x) from hi) hx

end Primary
end ReciprocalSums.DescentCohomology.Angle
end
