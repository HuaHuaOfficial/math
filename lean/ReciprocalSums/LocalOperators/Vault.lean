import ReciprocalSums.LocalOperators.Capital
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! A single finite lattice of test scalars for every
precision, with the codimension of the actual horizontal factor. The
extra power of two in each local signal costs a fixed number of bits,
never a loss in its rank. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal Module
open scoped Classical
local notation "O" => ℤ_[2]
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) {k l:ℕ}

theorem rank_register (l:ℕ):
    finrank O (L.space l)=2^n*(L.test.natDegree*l):=by
  obtain ⟨b⟩:=L.register l
  rw [finrank_eq_card_basis b,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

theorem rank_test {z:L.space k}
    (h:∀g:Polynomial (Store n), z * AdjoinRoot.mk (L.raised k) g=0→L.raised l∣g):
    2^n*(L.test.natDegree*l) ≤ imageRank z:=by
  obtain ⟨c⟩:=L.register k
  let : Module.Finite O (L.space k):=Module.Finite.of_basis c
  let T:=AdjoinRoot.modByMonicHom (L.monic l)
  let B:=(AdjoinRoot.mkₐ (L.raised k)).toLinearMap.comp T
  let F:=(Algebra.lmul O (L.space k) z).rangeRestrict.comp (B.restrictScalars O)
  have hi:Function.Injective F:=by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have he:z*AdjoinRoot.mk (L.raised k) (T x)=0:=congrArg Subtype.val hx
    exact (AdjoinRoot.mk_leftInverse (L.monic l) x).symm.trans
      (AdjoinRoot.mk_eq_zero.mpr (h (T x) he))
  rw [←L.rank_register]
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem cancel_left {z x:ArithmeticFiber n} (hp:Prime p) (hz:z≠0)
    (h:p^k∣z*x):p^(k-multiplicity p z)∣x:=by
  obtain ⟨h₁,h₂,_⟩:=fiber_arithmetic two_adic_irreducible n
  by_cases hs:k ≤ multiplicity p z
  · simp [Nat.sub_eq_zero_of_le hs]
  have hle:multiplicity p z≤k:=le_of_not_ge hs
  obtain ⟨u,hu,hn⟩:=(FiniteMultiplicity.of_prime_left hp hz).exists_eq_pow_mul_and_not_dvd
  have hk:p^k=p^multiplicity p z*p^(k-multiplicity p z):=by
    rw [←pow_add,Nat.add_sub_of_le hle]
  have hz':z*x=p^multiplicity p z*(u*x):=
    (congrArg (· * x) hu).trans (mul_assoc _ _ _)
  rw [hk,hz'] at h
  exact hp.pow_dvd_of_dvd_mul_left _ hn ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h)

theorem signal_rank (hp:Prime p)
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    (h0:∀f,φ f=0 ↔ (L.test:PowerSeries (Store n))^k∣f)
    (P:PowerSeries (Store n))
    (hn:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P≠0) (t:ℕ):
    2^n*(L.test.natDegree*(k-multiplicity p
      (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P)))≤
      imageRank ((2:L.space k)^t*φ P):=by
  let f:PowerSeries (Store n)→+*ArithmeticFiber n:=algebraMap _ _
  apply L.rank_test
  intro g hg
  rw [mul_assoc,←hφ,←map_mul] at hg
  have hd:=(h0 _).mp (L.loyal hg)
  apply (L.reflect _ _).mp
  apply cancel_left hp hn
  have hh:=map_dvd f hd
  rw [map_mul,map_pow] at hh
  exact (L.identifies.pow_pow (n:=k)).symm.dvd.trans hh

theorem large_set {z:L.space k} {r:ℕ} (hr:r ≤ imageRank z):
    ∃c:ℕ,∀e:ℕ,∃U:Finset (L.space k),2^((e-c)*r)≤U.card ∧
      ∀x∈U,∀y∈U,∀w:L.space k,(2:L.space k)^e∣w-z→(2:L.space k)^e∣(x-y)*w→x=y:=by
  obtain ⟨b⟩:=L.register k
  let : Free O (L.space k):=Free.of_basis b
  let : Module.Finite O (L.space k):=Module.Finite.of_basis b
  obtain ⟨c,hc⟩:=capacity z
  refine ⟨c,fun e=>?_⟩
  obtain ⟨U,hu,hU⟩:=hc e
  exact ⟨U,(Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)).trans hu,hU⟩

theorem solid (k t:ℕ) :
    ∃c:ℕ,∀e:ℕ,∃U:Finset (L.space k),2^((e-c)*(2^n*(L.test.natDegree*k)))≤U.card ∧
      ∀x∈U,∀y∈U,∀w:L.space k,(2:L.space k)^e∣w-(2:L.space k)^t→
        (2:L.space k)^e∣(x-y)*w→x=y:=by
  apply L.large_set
  apply L.rank_test
  intro g hg
  exact AdjoinRoot.mk_eq_zero.mp (L.loyal hg)

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! The test used on the geometric side remains prime
over the fractional coefficient field. No closure of that field is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal
open scoped Classical
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p)

theorem test_prime (hp:Prime p):Prime L.test:=by
  obtain ⟨hd,hl,_⟩:=value_ring two_adic_irreducible n
  let f:Polynomial (Store n)→+*ArithmeticFiber n:=
    (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)).comp Polynomial.coeToPowerSeries.ringHom
  have he (g:Polynomial (Store n)):p∣f g↔L.test∣g:=by
    have h:=L.reflect g 1
    rw [pow_one,raised,pow_one] at h
    exact h
  refine ⟨L.mark.monic.ne_zero,?_,?_⟩
  · intro hu
    exact hp.not_isUnit (L.identifies.isUnit_iff.mp (hu.map f))
  · intro a b hab
    have h:=(he (a*b)).mpr hab
    rw [map_mul] at h
    exact (hp.dvd_or_dvd h).imp (he a).mp (he b).mp

theorem irreducible_test (hp:Prime p)
    (K:Type) [Field K] [Algebra (Store n) K] [IsFractionRing (Store n) K]:
    Irreducible (L.test.map (algebraMap (Store n) K)):=by
  obtain ⟨hd,hl,_⟩:=value_ring two_adic_irreducible n
  exact (L.mark.monic.irreducible_iff_irreducible_map_fraction_map (K:=K)).mp
    (L.test_prime hp).irreducible

theorem scalar_degree (K:Type) [Field K] [Algebra (Store n) K]:
    (L.test.map (algebraMap (Store n) K)).natDegree=L.test.natDegree:=
  L.mark.monic.natDegree_map _

end ReciprocalSums.DescentCohomology.Pass.Lens
end

/-! The two simultaneous finite scalar sets used to
charge the ordinary line. Their saturation bounds are chosen before
the precision, the auxiliary prime and the representative of the signal. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal Module
open scoped Classical
variable {n:ℕ} {p:ArithmeticFiber n} (L:Lens p) {k:ℕ}

def quota (k ν:ℕ):ℕ:=2^n*(L.test.natDegree*(k-ν))

theorem deficit {ν:ℕ} (hν:ν≤k):
    Fintype.card (L.Index k)-L.quota k ν=2^n*(L.test.natDegree*ν):=by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,quota,
    ←Nat.mul_sub,←Nat.mul_sub,Nat.sub_sub_self hν]

theorem reserves (hp:Prime p)
    (φ:PowerSeries (Store n)→+*L.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g)
    (h0:∀f,φ f=0 ↔ (L.test:PowerSeries (Store n))^k∣f)
    (P:PowerSeries (Store n))
    (hn:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P≠0) (t s:ℕ):
    let q:=L.quota k (multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) P))
    ∃c w:ℕ,∀e:ℕ,∃U W:Finset (L.space k),
      2^((e-c)*Fintype.card (L.Index k))≤U.card ∧ 2^((e-w)*q)≤W.card ∧
      (∀x∈U,∀y∈U,(2:L.space k)^e∣(x-y)*(2:L.space k)^s→x=y) ∧
      ∀z:L.space k,(2:L.space k)^e∣z-2*φ P→∀x∈W,∀y∈W,
        (2:L.space k)^e∣(x-y)*((2:L.space k)^t*z)→x=y:=by
  intro q
  have hr:=L.signal_rank hp φ hφ h0 P hn (t+1)
  obtain ⟨c,hc⟩:=L.solid k s
  obtain ⟨w,hw⟩:=L.large_set (z:=(2:L.space k)^(t+1)*φ P) hr
  refine ⟨c,w,fun e=>?_⟩
  obtain ⟨U,hU,hu⟩:=hc e
  obtain ⟨W,hW,hx⟩:=hw e
  refine ⟨U,W,?_,hW,fun x a y b=>hu x a y b ((2:L.space k)^s) (by rw [sub_self];exact dvd_zero _),?_⟩
  · simpa only [Index,Fintype.card_prod,Fintype.card_fin] using hU
  intro z hz x a y b hh
  refine hx x a y b ((2:L.space k)^t*z) ?_ hh
  rw [pow_succ,mul_assoc,←mul_sub]
  exact dvd_mul_of_dvd_right hz _

end ReciprocalSums.DescentCohomology.Pass.Lens
end
