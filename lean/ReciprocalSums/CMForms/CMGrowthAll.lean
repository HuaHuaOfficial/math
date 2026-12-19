import ReciprocalSums.CMForms.CMArithmetic
import ReciprocalSums.CMForms.CMGauss
import ReciprocalSums.TateRepresentations.TateReal
import ReciprocalSums.LocalFields.OneDyadic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Content

/-! The mod-two Gauss statement detects unbounded algebraic degree
uniformly in the entire set of old ideal labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Drift

open Tate Return Filter Polynomial IsUltrametricDist ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
local notation "K₂" => ℂ_[2]

theorem two_divides {P:ℤ[X]} (hP:P.map (Int.castRingHom (ZMod 2))=0) :
    C (2:ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have hc := congrArg (fun f:Polynomial (ZMod 2) => f.coeff i) hP
  simp only [coeff_map,coeff_zero] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc

theorem primitive_degree (x:AA) :
    ∃ P:ℤ[X], P.map (Int.castRingHom (ZMod 2)) ≠ 0 ∧
     P.natDegree ≤ (minpoly ℚ x).natDegree ∧ aeval x P=0 := by
  let m := minpoly ℚ x
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) m
  have hf : f≠0 := IsFractionRing.integerNormalization_eq_zero_iff.not.mpr
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  have he : aeval x f=0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) m (minpoly.aeval ℚ x)
  refine ⟨f.primPart,?_,?_,?_⟩
  · intro hz
    have hu := f.isPrimitive_primPart (2:ℤ) (two_divides hz)
    norm_num [Int.isUnit_iff] at hu
  · rw [natDegree_primPart]
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    exact (IsFractionRing.coeff_integerNormalization_eq_zero_iff m i).mpr
      (coeff_eq_zero_of_natDegree_lt hi)
  · have hn : f.content ≠ 0 := content_eq_zero_iff.not.mpr hf
    rw [f.eq_C_content_mul_primPart,map_mul,aeval_C] at he
    exact (mul_eq_zero.mp he).resolve_left (by simpa using hn)

theorem finite_list (d:ℕ) :
    ∃ S:Finset ℤ[X],(∀P∈S,P.map (Int.castRingHom (ZMod 2)) ≠ 0) ∧
      ∀P:ℤ[X],P.map (Int.castRingHom (ZMod 2))≠0 → P.natDegree≤d →
         ∃Q∈S,C (2:ℤ) ∣ Q-P := by
  let φ := Int.castRingHom (ZMod 2)
  let T := {f:Polynomial (ZMod 2) // f≠0 ∧ f.natDegree≤d}
  let read : T → Fin (d+1) → ZMod 2 := fun f i => f.val.coeff i
  have hi : Function.Injective read := by
    intro f g he
    apply Subtype.ext
    ext i
    by_cases h:i≤d
    · exact congrFun he ⟨i,by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (f.property.2.trans_lt (by omega : d < i)),
        coeff_eq_zero_of_natDegree_lt (g.property.2.trans_lt (by omega : d < i))]
  let : Finite T := Finite.of_injective read hi
  let : Fintype T := Fintype.ofFinite T
  choose Q hQ using fun f:T => Polynomial.map_surjective φ (ZMod.ringHom_surjective φ) f.val
  refine ⟨Finset.univ.image Q,?_,?_⟩
  · intro P hP
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hP
    rw [hQ f]
    exact f.property.1
  intro P hP hd
  let t : T := ⟨P.map φ,hP,natDegree_map_le.trans hd⟩
  refine ⟨Q t,Finset.mem_image.mpr ⟨t,Finset.mem_univ t,rfl⟩,two_divides ?_⟩
  rw [Polynomial.map_sub,hQ t]
  exact sub_self _

theorem bound_degree {B:Type} [Fintype B] (x:AA) (Y:B→AA)
    (h:∀g:Γ ℚ,∃b:B,g x=Y b) :
    (minpoly ℚ x).natDegree≤Fintype.card B := by
  have hs := Algebra.IsSeparable.isSeparable ℚ x
  have sp := (inferInstance:Normal ℚ AA).splits x
  rw [←Polynomial.card_rootSet_eq_natDegree hs sp]
  have h₀ (y:(minpoly ℚ x).rootSet AA) : ∃ b:B,y.val=Y b := by
    obtain ⟨g,hg⟩ := ((isConjRoot_iff_mem_minpoly_rootSet hs.isIntegral).mpr
      y.property).symm.exists_algEquiv
    exact hg ▸ h g
  choose v hv using h₀
  exact Fintype.card_le_of_injective v fun a b he => Subtype.ext
    ((hv a).trans ((congrArg Y he).trans (hv b).symm))

variable {A : Type} [CommRing A] {p N q : ℕ} {f : Form p N}
    [IsDedekindDomain A] [Fintype (ClassGroup A)]
    (o : Oriented A f) {π : A →+* ZMod N} [NeZero N]
    (S:DyadicAt p π)
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem high_degree (R : Reps A N q) (hm:p%8=7) (hd:2∣N) (hfans:Fans π)
    (d:ℕ) :
    ∀ᶠ n in atTop,∀t:Label A,∀ (ιc:AA→+*ℂ) (x:AA),ιc x=raw o S t n →
        d<(minpoly ℚ x).natDegree := by
  obtain ⟨σ,hσ⟩ := Tate.place S o
  obtain ⟨B,hB,hcover⟩ := finite_list d
  have hh : ∀ᶠ n in atTop, ∀P∈B, ∀t:Label A,
      1/2 < ‖P.eval₂ (Int.castRingHom K₂) (point o S σ t n)‖ := by
    rw [eventually_all_finset]
    exact fun P hP => uniform o S hσ R hm hd hfans (hB P hP) (by norm_num)
  filter_upwards [hh] with n hn t ιc x hx
  by_contra! hd'
  obtain ⟨P,hP,hP',hp⟩ := primitive_degree x
  obtain ⟨Q,hQ,V,hV⟩ := hcover P hP (hP'.trans hd')
  have hx' : point o S σ t n=(σ.comp ιc) x := by rw [point,←hx]; rfl
  have he : P.eval₂ (Int.castRingHom K₂) (point o S σ t n)=0 := by
    rw [hx']
    have hu := congrArg (σ.comp ιc) hp
    rw [map_zero,aeval_def,Polynomial.hom_eval₂] at hu
    rwa [show Int.castRingHom K₂=(σ.comp ιc).comp (algebraMap ℤ AA) by ext; simp]
  have hw := congrArg (fun W:ℤ[X]=>W.eval₂ (Int.castRingHom K₂) (point o S σ t n)) hV
  simp only [eval₂_sub,he,sub_zero,eval₂_mul,eval₂_C] at hw
  rw [map_ofNat] at hw
  have hu := hn Q hQ t
  rw [hw,norm_mul,two_norm] at hu
  exact hu.not_ge (mul_le_of_le_one_right (by norm_num) (integral V (point_norm o S hσ hm hd t n)))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Drift
end

/-! A zero shift would give every true head at most 4h conjugates:
two cosets, h ideal classes, and two signs. This is incompatible with
the actual limiting Gauss norm, with no appeal to CM reciprocity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.TateImage Filter
open scoped Classical Topology
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N n q:ℕ} {f:Form p N} {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N}
   {P:Reps A N q} {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ}
   {a:ClassGroup A→ℤ_[2]} {b:cutGroup χ→ℤ_[2]}

theorem sign_cover (a:ClassGroup A→ℤ_[2]) (s:ZMod (2^n)) :
    ∃ L:ClassGroup A × Bool → Disk A n,
       ∀ v:Disk A n,coord a v=s → ∃t,L t=v := by
  have hs (i:ClassGroup A) : ∃u:U n,∀v:U n,coord a (i,v)=s → v=u ∨ v= -u := by
    by_cases h:∃u:U n,coord a (i,u)=s
    · obtain ⟨u,hu⟩ := h
      refine ⟨u,fun v hv => (digit_fibre v u).mp ?_⟩
      have he : red n (a i)-Dyadic.digit n v=red n (a i)-Dyadic.digit n u := hv.trans hu.symm
      rw [sub_eq_add_neg,sub_eq_add_neg] at he
      exact neg_injective (add_left_cancel he)
    exact ⟨1,fun v hv => (h ⟨v,hv⟩).elim⟩
  choose U hU using hs
  refine ⟨fun t => (t.1,if t.2 then U t.1 else -(U t.1)),?_⟩
  rintro ⟨i,v⟩ hv
  rcases hU i v hv with he|he
  · exact ⟨(i,true),by simp [he]⟩
  exact ⟨(i,false),by simp [he]⟩

theorem double_coset (χ:Quad ℚ) {τ:Γ ℚ} (hτ:χ τ= -1) :
    ∃R:Bool→Γ ℚ,∀g:Γ ℚ,∃i,∃t:cutGroup χ,g=R i*t.val := by
  refine ⟨fun i=>if i then τ else 1,fun g=>?_⟩
  rcases Int.units_eq_one_or (χ g) with h|h
  · exact ⟨false,⟨g,h⟩,by simp⟩
  refine ⟨true,⟨τ⁻¹*g,?_⟩,by simp⟩
  change χ (τ⁻¹*g)=1
  rw [map_mul,map_inv,h,hτ,inv_mul_cancel]

variable [Fintype (ClassGroup A)]

theorem head_degree (hχ:Cuts (-(p:ℚ)) χ) (hp:0<p)
    (h:∀g:cutGroup χ,Law ιc o e π P a g 0) (D:Fibre e o n) (d:Disk A n) :
    (minpoly ℚ ((liftJ ιc (D.genuine π P d) 0)⁻¹)).natDegree ≤
        Fintype.card (Bool × ClassGroup A × Bool) := by
  obtain ⟨τ,hτ⟩ := real_exists
  obtain ⟨R,hR⟩ := double_coset χ (hτ.outside hp hχ)
  obtain ⟨L,hL⟩ := sign_cover a (coord a d)
  apply Drift.bound_degree _ (fun i:Bool × ClassGroup A × Bool =>
    R i.1 ((liftJ ιc (D.genuine π P (L i.2)) 0)⁻¹))
  intro g
  obtain ⟨i,t,rfl⟩ := hR g
  obtain ⟨σ,hσ⟩ := h t n D
  have he := (hσ d).1
  rw [map_zero,add_zero] at he
  obtain ⟨j,hj⟩ := hL (σ d) he
  refine ⟨(i,j),?_⟩
  change R i (t.val ((liftJ ιc (D.genuine π P d) 0)⁻¹))=
    R i ((liftJ ιc (D.genuine π P (L j)) 0)⁻¹)
  rw [hj,map_inv₀ (t.val)]
  exact congrArg (fun z:AA => R i z⁻¹) (congrFun (hσ d).2 0)

variable [NeZero N] [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem shift_ne (S:DyadicAt p π) (hm:p%8=7) (hd:2∣N) (hfans:Fans π)
    (hχ:Cuts (-(p:ℚ)) χ)
    (h:∀g:cutGroup χ,Law ιc o S.e π P a g (b g)) : ∃g,b g≠0 := by
  by_contra! hh
  have he (g:cutGroup χ) : Law ιc o S.e π P a g 0 := hh g ▸ h g
  obtain ⟨n,hn⟩ := (Drift.high_degree o S P hm hd hfans
    (Fintype.card (Bool × ClassGroup A × Bool))).exists
  obtain ⟨D⟩ := fibre_exists o S.e hd n
  let d:Disk A n := (1,1)
  have hu := head_degree hχ (Fact.out:p.Prime).pos he D d
  apply (not_lt_of_ge hu)
  apply hn (⟨(P.rep d.1).val,(P.hN d.1).smaller hd⟩,1) ιc
  rw [map_inv₀,Distinguish.coordinate S hm hd,inv_inv]
  let I := (P.rep d.1).val
  exact congrArg (fun H:AddSubgroup A => cusp (H.map o.i.toAddMonoidHom))
    (by simpa only [map_one,Units.val_one] using (linked o S.e D I (1:ℤ_[2]ˣ)).symm :
      D.orbit I 1 = H o S.e I (n+2) 1)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end

/-! Normalise the same action. Its image in the original integral
coordinate may have positive index; no unit is presumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open scoped Classical Topology

variable {χ:Quad ℚ} {b:cutGroup χ→ℤ_[2]}

theorem primitive (hb:Continuous b) (ha:∀g h,b (g*h)=b g+b h) (hne:∃g,b g≠0) :
    ∃ d:ℕ, ∃ t:cutGroup χ →* ReciprocalSums.OnePlace.Dyadic,
       Continuous t ∧ Function.Surjective t ∧ ∀g,b g=(2:ℤ_[2])^d*(t g).toAdd := by
  let : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  obtain ⟨g,hg⟩ := hne
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ:Set (cutGroup χ)).Nonempty) hb.norm.continuousOn
  have hn : b x≠0 := norm_pos_iff.mp ((norm_pos_iff.mpr hg).trans_le (hx (Set.mem_univ g)))
  let d := (b x).valuation
  let u : ℤ_[2] := (2:ℤ_[2])^d
  have hu : u≠0 := pow_ne_zero _ (by norm_num)
  have hd (y:cutGroup χ) : u∣b y := by
    have h : ‖b y‖ ≤ ‖b x‖ := hx (Set.mem_univ y)
    rw [PadicInt.norm_eq_zpow_neg_valuation hn, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton,Nat.cast_ofNat] at h
    exact h
  have hh : ∀ y:cutGroup χ, ∃s:ℤ_[2],b y=u*s := hd
  choose s hs using hh
  have law (g h:cutGroup χ) : s (g*h)=s g+s h := by
    apply mul_left_cancel₀ hu
    rw [←hs,ha,mul_add,←hs,←hs]
  have one : s 1=0 := by
    have h := law 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let t : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic :=
    { toFun := fun y => Multiplicative.ofAdd (s y)
      map_one' := congrArg Multiplicative.ofAdd one
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (law g h) }
  have hc : Continuous t := by
    change Continuous s
    refine continuous_iff_continuousAt.mpr (fun g=> Metric.tendsto_nhds.mpr ?_)
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hb.tendsto g)
      (‖u‖*ε) (mul_pos (norm_pos_iff.mpr hu) hε)] with y hy
    rw [dist_eq_norm,hs y,hs g,←mul_sub,norm_mul] at hy
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hu)).mp hy
  refine ⟨d,t,hc,onto_unit (s:=x) t hc ?_,hs⟩
  change IsUnit (s x)
  refine ⟨PadicInt.unitCoeff hn,mul_left_cancel₀ hu ?_⟩
  rw [←hs,mul_comm u]
  exact (PadicInt.unitCoeff_spec hn).symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
