import ReciprocalSums.LevelStructures.CrossKHecke
import ReciprocalSums.Modularity.SpotB
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Statement

/-! Literal odd coefficients on a single Weierstrass equation. In
particular the bad Euler coefficients themselves have not been removed.
The modularity theorem is supplied explicitly at the downstream joint. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open ReciprocalSums.EulerFactors WeierstrassCurve ModularForm CongruenceSubgroup UpperHalfPlane
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
open scoped Classical ModularForm MatrixGroups
variable {m : WeierstrassCurve ℚ} {N : ℕ}
local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

lemma euler_good (m : WeierstrassCurve ℚ) (p : ℕ) :
    ∀ n : ℕ, eulerCoeff (aprime m p) (p:ℤ) n = localCoeff m p n
  | 0 => by rw [eulerCoeff_zero,localCoeff]
  | 1 => by rw [eulerCoeff_one,localCoeff]
  | n+2 => by rw [eulerCoeff_add_two,localCoeff,euler_good m p (n+1),euler_good m p n]


theorem factor_exact (h : Supports m N) (q : Nat.Primes) (ho : q.val ≠ 2) (n : ℕ) :
    eulerCoeff (EC.pair m q).1 (EC.pair m q).2 n =
      factor m N (recorded m) q.val n := by
  have he : EC.pair m q = pairAt m q.val := rfl
  rw [he,factor]
  split
  next hd =>
    rw [(h.2 q.val ho).mpr hd,Spot.euler_bad,recorded,ite_eq_right ho,
      aprime,dite_eq_left q.property,pointTrace]
  next hd =>
    have hh : (pairAt m q.val).2 = (q.val:ℤ) :=
      (pair_cases m q.val).resolve_right fun h₀ => hd ((h.2 q.val ho).mp h₀.1)
    rw [hh,←euler_good,aprime,dite_eq_left q.property,pointTrace]

theorem L_odd [m.IsElliptic] (h : Supports m N) {n : ℕ} (hn : Odd n) :
    m.LFunction n = a m N (recorded m) n := by
  have hn' : n ≠ 0 := by obtain ⟨r,hr⟩:=hn;omega
  rw [EC.LFunction_eq,euler_prod _ _ hn',a,ite_eq_right hn',
    ← prod_eulerSupport n (fun p => factor m N (recorded m) p (n.factorization p))]
  refine Finset.prod_congr rfl fun q hq => factor_exact h q ?_ _
  intro ht
  have hd := (Nat.mem_primeFactors.mp (Finset.mem_subtype.mp hq)).2.1
  rw [ht] at hd
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hd)

def OddForm (m : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∃ (M : ℕ) (g : CuspForm (Gamma1 M) 2), 0<M ∧
    Cusp.Trivial M g ∧ ∀ n : ℕ, Odd n → (qExpansion 1 (g:ℍ→ℂ)).coeff n =
      (a m N (recorded m) n:ℂ)

theorem exact_odd [m.IsElliptic]
    (hmod : OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem)
    (h : Supports m N) : OddForm m N := by
  obtain ⟨f,hε,ha⟩ := hmod m
  have : NeZero f.level := ⟨f.positive.ne'⟩
  refine ⟨f.level,f.form,f.positive,?_,fun n hn => ?_⟩
  · intro γ hγ
    have hu : IsUnit (γ 1 1:ZMod f.level) :=
      (Group.isUnit (⟨γ,hγ⟩ : Gamma0 f.level)).map (Gamma0Map f.level)
    have hd := f.diamond γ hγ
    rw [hε,MulChar.one_apply hu,one_smul] at hd
    exact hd
  · rw [←L_odd h hn]
    exact ha n

end ReciprocalSums.CrossPrime.Triad.Series
