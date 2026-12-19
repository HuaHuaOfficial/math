import ReciprocalSums.LocalRamification.RamRigidity
import ReciprocalSums.LocalFields.OneLocalCyc
import ReciprocalSums.QuadraticOrders.Sample
import ReciprocalSums.RayClassGroups.Anti
import ReciprocalSums.LocalRamification.RamRoot
import ReciprocalSums.CMForms.CMPlaceTwo
/-! Every dyadic unit arises on all dyadic roots by one true inertia element,
which lies over the same CM field, and leaves every odd ray character unchanged. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open NumberField Ideal
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {w₀:ℤ_[2]ˣ}
open scoped Pointwise
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ} {p:ℕ}

def Rotor (ρ:ZI→+*k) (w:ℤ_[2]ˣ) (g:cutGroup χ) : Prop :=
  Inertia ρ g.val ∧ AtInertia 2 g.val ∧ cyc g.val=w

theorem rotor (ρ:ZI→+*k) (hp:p.Prime) (hm:p%8=7)
    (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (w:ℤ_[2]ˣ) : ∃ g:cutGroup χ, Rotor ρ w g := by
  let Q := RingHom.ker ρ
  have hQ : Q.IsPrime := RingHom.ker_isPrime ρ
  have hc : CharP (ZI ⧸ Q) 2 := by
    refine ⟨fun n => ?_⟩
    rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    change ρ (n:ZI)=0 ↔ 2∣n
    rw [map_natCast,CharP.cast_eq_zero_iff k 2]
  obtain ⟨τ,hτ,hv⟩ := cyc_at_inertia Q w
  have ha : AtInertia 2 τ := ⟨Q,hQ,hc,hτ⟩
  have hb : τ∈cutGroup χ := by
    let := cut_number_field hχ
    let := quadratic_order (cut_degree hχ)
    obtain ⟨x,hx⟩ := cut_root hχ
    obtain ⟨δ,ω,_,hδ,hω⟩ := integral_pair (by omega : p%4=3) hx
    let f := algebraMap (𝓞 (cutField χ)) ZI
    have hδ' : (f δ)^2= -(p:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
    have hω' : 2*f ω=1+f δ := by
      simpa only [map_mul,map_ofNat,map_add,map_one] using congrArg f hω
    rw [←cut_base hχ hδ']
    exact (split_inertia hp hδ' hω' (omega_mod2 hm hδ' hω')
      Nat.prime_two (by omega) ha).1
  refine ⟨⟨τ,hb⟩,?_,ha,hv⟩
  intro t
  exact sub_eq_zero.mp (show ρ (τ • t)-ρ t=0 by
    rw [←map_sub]
    exact (Ideal.Quotient.eq.mp (hτ t) : τ • t-t∈Q))

theorem rotors (ρ:ZI→+*k) (hp:p.Prime) (hm:p%8=7)
    (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) :
    ∃ g:ℤ_[2]ˣ→cutGroup χ, g 1=1 ∧ ∀ w, Rotor ρ w (g w) := by
  choose g hg using rotor ρ hp hm hχ
  refine ⟨fun w=>if w=1 then 1 else g w,ite_eq_left rfl,fun w=>?_⟩
  change Rotor ρ w (if w=1 then 1 else g w)
  split_ifs with hw
  · subst w
    obtain ⟨Q,hQ,hc,_⟩:=(hg 1).2.1
    refine ⟨fun t=>?_,⟨Q,hQ,hc,fun t=>?_⟩,?_⟩
    · change ρ ((1:GI) • t)=ρ t
      rw [one_smul]
    · change Ideal.Quotient.mk Q ((1:GI) • t)=Ideal.Quotient.mk Q t
      rw [one_smul]
    exact map_one cyc
  exact hg w

variable {g:cutGroup χ}

omit [CharP k 2] in
theorem Rotor.rotates (hg:Rotor ρ w₀ g) (n:ℕ) {z:AA} (hz:z^(2^n:ℕ)=1) :
    g.val z=z^(red n w₀.val).val := by
  rw [←hg.2.2]
  exact cyclotomicCharacter.spec 2 (n:=n)
      (MulSemiringAction.toRingAut GI AA g.val) z hz

omit [CharP k 2] in
theorem Rotor.ray (hg:Rotor ρ w₀ g) {r n:ℕ} {u:cutGroup χ}
    {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Digit n} (hr:Odd r)
    (hψ:ReciprocalSums.RayClassGroups.Signed r u ψ) : ψ g=1 := by
  apply hψ.2.2.1
  have hn : ¬2∣r := by obtain ⟨l,hl⟩:=hr; omega
  exact ReciprocalSums.RayClassGroups.inertia_off (k:=1) hn (by simp) hg.2.1

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire

end


/-! Transport along genuine two-adic inertia. There is no assumption
of continuity of a global embedding ℂ → ℂ₂. Take the closure of the graph
only on algebraic arguments and construct fixed algebraic approximations
for all coefficients of the ordinary parametrisation. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
open NumberField Ideal
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {w₀:ℤ_[2]ˣ}
open scoped Pointwise
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ} {p:ℕ}

open AxisPair.PrincipalTest

def graph (e:AA→+*K₂) (g:GI) : Subring (K₂×K₂) :=
  (e.prod (e.comp g.toRingHom)).range
def shadow (e:AA→+*K₂) (g:GI) := (graph e g).topologicalClosure
theorem graph_pair (e:AA→+*K₂) (g:GI) (a:AA) : (e a,e (g a))∈graph e g :=
  ⟨a,rfl⟩

variable {e:AA→+*K₂} {g:cutGroup χ}

theorem initial_store (he:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1) (x:AA) :
    x∈store ρ ↔ ‖e x‖≤1 := by
  have low (b:ZI) (hb:ρ b≠0) : 1 ≤ ‖e (algebraMap ZI AA b)‖ :=
    le_of_not_gt (mt (he b).mpr hb)
  constructor
  · intro hx
    obtain ⟨u,a,b,hb,hz,_⟩ := mem_store.mp hx
    have ha := integral_two e a
    rw [hz,map_mul,norm_mul] at ha
    exact (le_mul_of_one_le_left (norm_nonneg _) (low b hb)).trans ha
  intro hx
  rcases valuation (ℓ:=2) ρ x with h|h
  · exact h
  by_cases h0:x=0
  · rw [h0]; exact (store ρ).zero_mem
  obtain ⟨u,hu⟩ := mem_store.mp h
  have hn : u≠0 := by
    intro hz
    obtain ⟨a,b,hb,ha,hq⟩ := hu
    rw [hz,mul_zero] at hq
    have hlt := (he _).mp hq
    have hh : 1 ≤ ‖e x⁻¹‖ := by
      have hp:0<‖e x‖ := norm_pos_iff.mpr ((map_ne_zero_iff e e.injective).mpr h0)
      rw [map_inv₀,norm_inv,←one_div,le_div_iff₀ hp,one_mul]
      exact hx
    rw [ha,map_mul,norm_mul] at hlt
    exact hlt.not_ge (one_le_mul_of_one_le_of_one_le (low _ hb) hh)
  exact mem_store.mpr ⟨u⁻¹,by simpa using hu.inv hn⟩

private theorem improves (he:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)
    (hg:Rotor ρ w₀ g) (n:ℕ) {x:AA} (hx:‖e x‖≤(1/2:ℝ)^n) :
    ‖e (g.val x)‖≤(1/2:ℝ)^n := by
  have hb (y:AA) : y/2^n ∈ store ρ ↔ ‖e y‖≤(1/2:ℝ)^n := by
    rw [initial_store he,map_div₀,map_pow,map_ofNat,norm_div,norm_pow,two_norm,
        div_le_iff₀ (by positivity),one_mul]
  obtain ⟨w,hw⟩ := mem_store.mp ((hb _).mpr hx)
  have h : Sp ρ (g.val (x/2^n)) w := hw.transfer (RingHom.id k) hg.1
  rw [map_div₀,map_pow,map_ofNat] at h
  exact (hb _).mp (mem_store.mpr ⟨_,h⟩)

theorem shadow_actual (he:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)
    (hg:Rotor ρ w₀ g) (x:AA) {y:K₂} (hy:(e x,y)∈shadow e g.val) :
    e (g.val x)=y := by
  have hy₀ : ((0:K₂),e (g.val x)-y)∈shadow e g.val := by
    have hm := (shadow e g.val).sub_mem ((graph e g.val).le_topologicalClosure
      (graph_pair e g.val x)) hy
    change (e x-e x,e (g.val x)-y)∈shadow e g.val at hm
    rwa [sub_self] at hm
  by_contra hbad
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hbad)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1:ℝ)/2<1)
  let B:= (1/2:ℝ)^n
  let W := {t:K₂×K₂ | B≤‖t.1‖ ∨ ‖t.2‖≤B}
  have hw : IsClosed W := (isClosed_le continuous_const continuous_fst.norm).union
    (isClosed_le continuous_snd.norm continuous_const)
  have hr : (graph e g.val:Set (K₂×K₂)) ⊆ W := by
    rintro t ⟨z,rfl⟩
    change B≤‖e z‖ ∨ ‖e (g.val z)‖≤B
    exact (le_total B ‖e z‖).imp id (improves he hg n)
  have hu : B≤‖(0:K₂)‖ ∨ ‖e (g.val x)-y‖≤B :=
    (closure_minimal hr hw) hy₀
  rw [norm_zero] at hu
  exact hn.not_ge (hu.resolve_left (not_le.mpr (by unfold B; positivity)))

private theorem lift_fixed (hg:Rotor ρ w₀ g) (e:AA→+*K₂) (n:ℕ) (hn:0<n)
    {z:K₂} (hz:z^(2^n:ℕ)=z) : (z,z)∈graph e g.val := by
  by_cases hz₀ : z=0
  · rw [hz₀];exact (graph e g.val).zero_mem
  let m := 2^n-1
  have hm : 2^n=m+1 := (Nat.sub_add_cancel (show 0<(2:ℕ)^n by positivity)).symm
  have hodd : ¬2∣m := by
    have h:=dvd_pow_self (2:ℕ) hn.ne'
    omega
  have hp : 0 < m := by omega
  have he : z^m=1 := by
    apply mul_right_cancel₀ hz₀
    rw [←pow_succ,←hm,hz,one_mul]
  obtain ⟨w,hw⟩ := integral_unity hp
  let : NeZero m := ⟨hp.ne'⟩
  have hg' : g.val • w=w := by
    have h : (g.val • w)^m=1 := by
      change (MulSemiringAction.toRingAut GI ZI g.val w)^m=1
      rw [←map_pow,hw.pow_eq_one,map_one]
    obtain ⟨i,_,hi⟩:=hw.eq_pow_of_pow_eq_one h
    have hu := reduce_primitive ρ (mt (CharP.cast_eq_zero_iff k 2 m).mp hodd) hw
    have hj : (ρ w)^i=(ρ w)^1 := by rw [←map_pow,hi,hg.1 w,pow_one]
    have hv := (hu.isOfFinOrder hp.ne').pow_eq_pow_iff_modEq.mp hj
    rw [←hu.eq_orderOf,hw.eq_orderOf] at hv
    exact hi.symm.trans (((hw.isOfFinOrder hp.ne').pow_eq_pow_iff_modEq.mpr hv).trans
      (pow_one w))
  have h₁ := hw.map_of_injective (f:=algebraMap ZI AA) RingOfIntegers.coe_injective
  have h₂ := h₁.map_of_injective e.injective
  obtain ⟨i,_,hi⟩ := h₂.eq_pow_of_pow_eq_one he
  have hg'' : g.val (algebraMap ZI AA w)=algebraMap ZI AA w :=
    congrArg (algebraMap ZI AA) hg'
  rw [←hi]
  simpa only [map_pow,hg''] using graph_pair e g.val ((algebraMap ZI AA w)^i)

private theorem exact_period {y:D} (hy:y∈coeffs) (he:step 1 y=y^2) (i:ℤ) :
    ∃d:ℕ, 0<d ∧ y i^(2^d:ℕ)=y i := by
  obtain ⟨d,hd,hq⟩ := (mem.mp hy).1 (1/2) (by norm_num)
  have hs (i:ℤ) : y (i+1)=y i^2 := congrFun he i
  have hr (n:ℕ) (i j:ℤ) (h:i≡j [ZMOD d]) : ‖y i-y j‖≤(1/2:ℝ)^(n+1) := by
    induction n generalizing i j with
    | zero => simpa only [zero_add,pow_one] using hq _ _ h
    | succ n ih =>
      have hg := sq_gain (r:=(1/2:ℝ)^(n+1))
        (by
          simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
            (by omega : 1≤n+1)) (bound hy _) (ih _ _ (h.sub_right 1))
      rw [pow_succ _ (n+1)]
      simpa only [←hs,sub_add_cancel] using hg
  have ht (n:ℕ) : y i^(2^n:ℕ) = y (i+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,Nat.cast_succ,←add_assoc,hs]
  refine ⟨d.toNat,by omega,?_⟩
  rw [ht]
  by_contra hb
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hb))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1:ℝ)/2<1)
  have hv := hr n i (i+d.toNat) (Int.modEq_iff_dvd.mpr (by rw [show i+↑d.toNat-i=d by omega]))
  exact hn.not_ge (hv.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))

theorem coefficient_fixed (hg:Rotor ρ w₀ g) (e:AA→+*K₂) {x:D} (hx:x∈coeffs) (i:ℤ) :
    (x i,x i)∈shadow e g.val := by
  have ha (n:ℕ) (x:D) (hx:x∈coeffs) :
      ∃ v:K₂, (v,v)∈graph e g.val ∧ ‖x i-v‖≤(1/2:ℝ)^n := by
    induction n generalizing x with
    | zero => exact ⟨0,(graph e g.val).zero_mem,by rw [sub_zero,pow_zero];exact bound hx i⟩
    | succ n ih =>
      obtain ⟨y,hy,hd,hr⟩ := teich (mem.mp hx).1 (bound hx) (first hx)
      have ht := halve (coeffs.sub_mem hx hy) (hd.symm)
      obtain ⟨v,hv,hw⟩ := ih _ ht
      obtain ⟨m,hp,hm⟩ := exact_period hy hr i
      have h₁ := lift_fixed hg e _ hp hm
      refine ⟨y i+2*v,(graph e g.val).add_mem h₁
        ((graph e g.val).mul_mem (ofNat_mem (graph e g.val) 2) hv),?_⟩
      rw [show x i-(y i+2*v)=2*(half (x-y) i-v) by
        simp only [half,Pi.sub_apply];ring,norm_mul,two_norm,pow_succ']
      exact mul_le_mul_of_nonneg_left hw (by norm_num)
  change (x i,x i) ∈ closure (graph e g.val:Set (K₂×K₂))
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1:ℝ)/2<1)
  obtain ⟨v,hv,hw⟩ := ha n x hx
  refine ⟨(v,v),hv,?_⟩
  rw [Prod.dist_eq,dist_eq_norm,max_self]
  exact hw.trans_lt hn

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

theorem moves_root (hg:Rotor ρ w₀ g) (e:AA→+*K₂)
    {n:ℕ} {z:K₂} (hz:z^(2^n:ℕ)=1) : (z,z^(red n w₀.val).val)∈shadow e g.val := by
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot AA (2^n)
  obtain ⟨i,_,hi⟩ := (hw.map_of_injective e.injective).eq_pow_of_pow_eq_one hz
  have ht : (w^i)^(2^n:ℕ)=1 := by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  exact (graph e g.val).le_topologicalClosure (by
    rw [←hi,←map_pow,←map_pow,←hg.rotates n ht]
    exact graph_pair e g.val _)

private theorem graph_poly (hg:Rotor ρ w₀ g) {x y:K₂} (ha:(x,y)∈shadow e g.val)
    {P:Poly} (hp:P∈intPoly) (i:ℤ) : (ev i x P,ev i y P)∈shadow e g.val := by
  let R := shadow e g.val
  change ((ev i x).prod (ev i y)) P∈R
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  refine R.sum_mem (fun j _=>?_)
  rw [map_mul,map_pow]
  apply R.mul_mem
  · change (ev i x (C (P.coeff j)),ev i y (C (P.coeff j)))∈R
    rw [ev_C,ev_C]
    exact coefficient_fixed hg e (mem_poly.mp hp j) i
  apply R.pow_mem
  change (ev i x X,ev i y X)∈R
  rw [ev_X,ev_X]
  exact ha

theorem moves_series (hg:Rotor ρ w₀ g) (e:AA→+*K₂) {c t:D} {P:ℕ→Poly}
    (ht:Train c t P) (i:ℤ) {n:ℕ} {z:K₂} (hz:z^(2^n:ℕ)=1) :
    (view P i (z-1),view P i (z^(red n w₀.val).val-1))∈shadow e g.val := by
  have hu : (z^(red n w₀.val).val)^(2^n:ℕ)=1 := by rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]
  have ha : (z-1,z^(red n w₀.val).val-1)∈shadow e g.val :=
    (shadow e g.val).sub_mem (moves_root hg e hz) (shadow e g.val).one_mem
  apply (graph e g.val).isClosed_topologicalClosure.mem_of_tendsto
    ((ht.tends i (close_root hz)).prodMk_nhds (ht.tends i (close_root hu)))
  exact Eventually.of_forall fun m=>graph_poly hg ha (ht.jet m).good i

theorem actual_rotation (hg:Rotor ρ w₀ g) (he:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)
    {c t:D} {P:ℕ→Poly} (ht:Train c t P) (i:ℤ) {n:ℕ} {z:K₂} (hz:z^(2^n:ℕ)=1)
    {x:AA} (hx:e x=view P i (z-1)) :
    e (g.val x)=view P i (z^(red n w₀.val).val-1) := by
  apply shadow_actual he hg
  rw [hx]
  exact moves_series hg e ht i hz

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
