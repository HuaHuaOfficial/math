import ReciprocalSums.Descent.QuadraticForms.Padic
import ReciprocalSums.Descent.Digit
import ReciprocalSums.LocalOperators.Core
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import ReciprocalSums.ComplexMultiplication.CMLogUnit

/-! Every finite odd p-adic field has an infinite
procyclic quotient of its absolute Galois group; taking a normalized
dyadic logarithm of its action on roots requires no local Artin map. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tame
open Filter ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Branch
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology

theorem odd_kernel {S R:Type} [CommRing S] [IsDomain S] [CommRing R]
    (f:S→+*R) (h2:(2:R)≠0) (n:ℕ) (x:S) (hx:x^(2^n:ℕ)=1) (hy:f x=1): x=1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ,pow_mul,sq_eq_one_iff] at hx
    rcases hx with h|h
    · exact ih h
    have he:=congrArg f h
    rw [map_pow,hy,one_pow,map_neg,map_one] at he
    exact (h2 (by rw [←one_add_one_eq_two,eq_neg_iff_add_eq_zero.mp he])).elim

theorem bounded_twists (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (ho:p≠2) :
    ∃n:ℕ,∀z:K,¬ IsPrimitiveRoot z (2^(n+2)) := by
  have : CharZero K:=charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : Algebra ℤ_[p] K:=
    ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K:=IsScalarTower.of_algebraMap_eq' rfl
  have : Module.IsTorsionFree ℤ_[p] K:=.trans_faithfulSMul ℤ_[p] ℚ_[p] K
  let S:=integralClosure ℤ_[p] K
  have : IsFractionRing S K:=IsIntegralClosure.isFractionRing_of_finite_extension
    ℤ_[p] ℚ_[p] K S
  have : IsDedekindDomain S:=IsIntegralClosure.isDedekindDomain ℤ_[p] ℚ_[p] K S
  have : Module.Finite ℤ_[p] S:=IsIntegralClosure.finite ℤ_[p] ℚ_[p] K S
  have : Module.Free ℤ_[p] S:=IsIntegralClosure.module_free ℤ_[p] ℚ_[p] K S
  obtain ⟨_,_,hp,hfin⟩:=upper (Module.finBasisOfFinrankEq ℤ_[p] S
    (IsIntegralClosure.rank ℤ_[p] ℚ_[p] K S))
  let R:=Disc.modBy (p:S)
  have :Finite R:=hfin p (Fact.out:p.Prime).ne_zero
  have :Nontrivial R:=by
    by_contra! hs
    exact hp (Ideal.span_singleton_eq_top.mp (Ideal.Quotient.subsingleton_iff.mp hs))
  let f:S→+*R:=Ideal.Quotient.mk _
  have hc:p.Coprime 2:=(Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr ho
  have hu:IsUnit (2:ℤ_[p]):=by
    simpa using PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hc)
  have h2:(2:R)≠0:=by
    have hh := (hu.map (f.comp (algebraMap ℤ_[p] S))).ne_zero
    rw [map_ofNat] at hh
    exact hh
  refine ⟨Nat.card R,?_⟩
  intro z hz
  let N:=2^(Nat.card R+2)
  have hpz:z^N=1:=hz.pow_eq_one
  have hi:IsIntegral ℤ_[p] z:=by
    apply IsIntegral.of_pow (show 0<N by unfold N; positivity)
    rw [hpz]
    exact isIntegral_one
  let x:S:=⟨z,hi⟩
  have hx:x^N=1:=by apply Subtype.ext;exact hpz
  have ht:IsOfFinOrder (f x):=isOfFinOrder_iff_pow_eq_one.mpr
    ⟨N,by unfold N; positivity,by rw [←map_pow,hx,map_one]⟩
  have he:z^orderOf (f x)=1:=congrArg Subtype.val (odd_kernel f h2 (Nat.card R+2) (x^orderOf (f x))
    (by rw [←pow_mul,mul_comm,pow_mul,hx,one_pow]) (by rw [map_pow,pow_orderOf_eq_one]))
  have ha:=Nat.le_of_dvd ht.orderOf_pos (hz.dvd_of_pow_eq_one _ he)
  exact (Nat.not_le_of_lt (lt_of_le_of_lt (Nat.le_add_right (Nat.card R) 2)
    Nat.lt_two_pow_self)) (ha.trans (orderOf_le_card (x:=f x)))

variable {K:Type} [Field K] [CharZero K]

def unitsG (K:Type) [Field K] : Γ K →* ℤ_[2]ˣ :=
  (cyclotomicCharacter (Ω K) 2).comp
    (MulSemiringAction.toRingAut (Γ K) (Ω K))

theorem all_levels (n:ℕ) (x:ℤ_[2]ˣ)
    (h:log4 x=0) (h0:redU 2 x=1) : redU (n+2) x=1 := by
  rcases (kernel n x).mp (by rw [h,map_zero]) with a|a
  · exact a
  have b:=red_compat (show 2≤n+2 by omega) x.val
  have hn:red (n+2) x.val= -1:=congrArg Units.val a
  have hp:red 2 x.val=1:=congrArg Units.val h0
  rw [hn,hp,map_neg,map_one] at b
  exact ((by decide:(-1:ZMod (2^2))≠1) b).elim

theorem nonzero_angle (p:ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (ho:p≠2) : ∃g:Γ K,log4 (unitsG K g) ≠ 0 := by
  by_contra! hx
  let e:Γ K →* (ZMod (2^(0+2)))ˣ := (redU (0+2)).comp (unitsG K)
  have he:Continuous e:=(ReciprocalSums.OnePlace.unitLevel_cont 0).comp
    (cyclotomicCharacter.continuous 2 K (Ω K))
  have ou:IsOpen (e.ker:Set (Γ K)) :=
    (isOpen_discrete ({1}:Set (ZMod (2^(0+2)))ˣ)).preimage he
  let C:ClosedSubgroup (Γ K):=⟨e.ker,isClosed_singleton.preimage he⟩
  let L:=IntermediateField.fixedField C.toSubgroup
  have hL:L.fixingSubgroup=e.ker:=InfiniteGalois.fixingSubgroup_fixedField C
  have :FiniteDimensional K L:=(InfiniteGalois.isOpen_iff_finite L).mp (by rw [hL];exact ou)
  have :FiniteDimensional ℚ_[p] L:=FiniteDimensional.trans ℚ_[p] K L
  obtain ⟨n,hn⟩:=bounded_twists p L ho
  obtain ⟨z,hz⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω K) (2^(n+2))
  have hzL:z∈L:=by
    rintro ⟨g,hg⟩
    have hu:=all_levels n (unitsG K g) (hx g) hg
    have h:=cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut (Γ K) (Ω K) g)
      z hz.pow_eq_one
    change g z=z^(red (n+2) (unitsG K g).val).val at h
    have hv:red (n+2) (unitsG K g).val=1:=congrArg Units.val hu
    let _ : Fact (1 < 2^(n+2)) :=
      ⟨Nat.one_lt_pow (show n+2≠0 by omega) (by decide)⟩
    rw [hv,ZMod.val_one,pow_one] at h
    exact h
  apply hn ⟨z,hzL⟩
  exact ⟨Subtype.ext hz.pow_eq_one,fun l e=>hz.dvd_of_pow_eq_one l (congrArg Subtype.val e)⟩

open Multiplicative
theorem profile {G:Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {b:G→ℤ_[2]} (hb:Continuous b) (ha:∀g h,b (g*h)=b g+b h) (hne:∃g,b g≠0) :
    Nonempty (Spiral G) := by
  obtain ⟨g,hg⟩ := hne
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ:Set (G)).Nonempty) hb.norm.continuousOn
  have hn : b x≠0 := norm_pos_iff.mp ((norm_pos_iff.mpr hg).trans_le (hx (Set.mem_univ g)))
  let d := (b x).valuation
  let u : ℤ_[2] := (2:ℤ_[2])^d
  have hu : u≠0 := pow_ne_zero _ (by norm_num)
  have hd (y:G) : u∣b y := by
    have h : ‖b y‖ ≤ ‖b x‖ := hx (Set.mem_univ y)
    rw [PadicInt.norm_eq_zpow_neg_valuation hn, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton,Nat.cast_ofNat] at h
    exact h
  have hh : ∀ y:G, ∃s:ℤ_[2],b y=u*s := hd
  choose s hs using hh
  have law (g h:G) : s (g*h)=s g+s h := by
    apply mul_left_cancel₀ hu
    rw [←hs,ha,mul_add,←hs,←hs]
  have one : s 1=0 := by
    have h := law 1 1
    rw [one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hc : Continuous s := by
    refine continuous_iff_continuousAt.mpr (fun g=> Metric.tendsto_nhds.mpr ?_)
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hb.tendsto g)
      (‖u‖*ε) (mul_pos (norm_pos_iff.mpr hu) hε)] with y hy
    rw [dist_eq_norm,hs y,hs g,←mul_sub,norm_mul] at hy
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hu)).mp hy
  have hsu : IsUnit (s x) := by
    refine ⟨PadicInt.unitCoeff hn,mul_left_cancel₀ hu ?_⟩
    rw [←hs,mul_comm u]
    exact (PadicInt.unitCoeff_spec hn).symm
  let r : ℤ_[2] := ↑(hsu.unit⁻¹)
  have hr : r*s x=1:=hsu.val_inv_mul
  let e (n:ℕ):G→* Multiplicative (ZMod (2^n)) :=
    { toFun:=fun y=>ofAdd (red n (r*s y))
      map_one':=by simp [one]
      map_mul':=by intro i j;rw [law,mul_add,map_add,ofAdd_add] }
  refine ⟨⟨x,e,?_,?_,?_⟩⟩
  · intro n y
    have hc':Continuous (red n):=ReciprocalSums.OnePlace.shave_cont _
    have h:=hc'.comp (continuous_const.mul hc : Continuous (fun y=>r*s y))
    exact (h.tendsto y).eventually
      (isOpen_discrete ({red n (r*s y)}:Set (ZMod (2^n))) |>.eventually_mem
        (Set.mem_singleton _))
  · intro n
    change ofAdd (red n (r*s x))=_
    rw [hr,map_one]
  intro n m h y hy
  change red m (r*s y)=0 at hy
  change red n (r*s y)=0
  rw [←red_compat h,hy,map_zero]

theorem true_spiral (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [CharZero K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (ho:p≠2) :
    Nonempty (Spiral (Γ K)) :=
  profile (b:=fun g=>log4 (unitsG K g))
    (ReciprocalSums.CMCharacters.logarithm_cont.comp (cyclotomicCharacter.continuous 2 K (Ω K)))
    (by intro g h; rw [map_mul,log4_mul]) (nonzero_angle p ho)

end ReciprocalSums.DescentCohomology.Tame
end
