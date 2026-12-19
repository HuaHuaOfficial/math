import ReciprocalSums.ModularProjectors.GoodSingle
import ReciprocalSums.Diophantine.GeometricReduction
import ReciprocalSums.Frobenius.InertiaFlip
import ReciprocalSums.ModularProjectors.GoodModular

/-! Production of the simultaneous specialization. The prime
is arbitrary above a single finite bound, with no splitting or
ordinarity condition. All necessary units are selected before p. -/
set_option autoImplicit false
set_option maxHeartbeats 1030000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open ReciprocalSums.ModularForms.Projector ReciprocalSums.ModularForms.Projector.HeckeSpan UpperHalfPlane Inert
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.Return.Landing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer Good TateImage
open scoped Classical

variable {k : Type} [Field k] {p : ℕ} [hpr : Fact p.Prime] [CharP k p]
    (ρ : ZI →+* k) (j : AA →+* ℂ)

theorem at_old_unit {x : ℚ} (hx : x≠0) (hd : x.den<p) (hn : x.num.natAbs<p) :
    Preserved (j.comp (inc ρ)) (drop ρ) x := by
  have h : Sp ρ (ι ℚ x) (subfield k (muBar x p)) := rat_place ρ hd
  let r : store ρ := ⟨ι ℚ x,mem_store.mpr ⟨_,h⟩⟩
  refine ⟨r,?_,?_⟩
  · change j (ι ℚ x) = _
    simp
  rw [show drop ρ r=subfield k (muBar x p) from (spec ρ r).unique h]
  rw [muBar,map_div₀,map_intCast,map_natCast]
  exact div_ne_zero (int_cast_large (by exact (Rat.num_ne_zero.mpr hx)) hn)
    (fun h => hd.not_ge (Nat.le_of_dvd x.den_pos ((CharP.cast_eq_zero_iff k p x.den).mp h)))

variable {K : Type} [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] [CharP K p]
    {m : ℚ} {b : ℕ → ℚ} {F : ℍ → ℂ} {A : Coord IntCoord}
    {M d : ℕ} {L : PeriodPair} {α β : ℂ}
    (H : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))

def over_rational (K : Type) [Field K] [Algebra (PowerSeries k) K]
    [IsFractionRing (PowerSeries k) K] [CharP K p]
    (hd : m.den<p) :
    System (j.comp (inc ρ)) (drop ρ) (m:ℂ) (subfield k (muBar m p))
      (subfield K (muBar m p)) where
  injective := j.injective.comp (show Function.Injective (inc ρ) from fun _ _ h => Subtype.ext h)
  par := ⟨ι ℚ m,mem_store.mpr ⟨_,rat_place ρ hd⟩⟩
  complex := by change j (ι ℚ m) = _;simp
  residual := (spec ρ _).unique (rat_place ρ hd)
  generic := by
    let h := ((algebraMap (PowerSeries k) K).comp PowerSeries.C).comp
      (subfield k (ℓ:=p))
    change h (muBar m p) = _
    simp only [muBar,map_div₀,map_intCast,map_natCast]

local notation "V" => freq m F b M
local notation "J" => Orders V

def height (x : ℚ) : ℕ := max x.den x.num.natAbs

def toll (m : ℚ) (F : ℍ → ℂ) (b : ℕ → ℚ) (M d : ℕ)
    [Fintype (Orders (freq m F b M))] (A : Coord IntCoord) : ℕ :=
  max (max 3 (modelBound m))
    (max (PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1))).natAbs
      (Finset.univ.sup fun i : Orders (freq m F b M) =>
        max (d*i.val) (height (freq m F b M (pivot (freq m F b M) i) i.val))))

variable [Fintype (Orders (freq m F b M))]

theorem outside (h : Chart A (fun z => periodMap H he (F z)))
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0)
    (hd : d≠0) (hc : ∀ i : J, (pivot V i).val ∈ space m F b M d)
    (hp : toll m F b M d A < p) (hnp : ¬p∣M) :
    defect m p F = 0 := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  obtain ⟨hl,hΔ⟩ := max_lt_iff.mp h₁
  obtain ⟨hy,ht⟩ := max_lt_iff.mp h₂
  have hsize (i : J) : d*i.val<p ∧ height (V (pivot V i) i.val)<p :=
    max_lt_iff.mp (lt_of_le_of_lt (Finset.le_sup (f:=fun i : J =>
      max (d*i.val) (height (V (pivot V i) i.val))) (Finset.mem_univ i)) ht)
  obtain ⟨Q,hQ,hchar⟩ := prime_above hpr.out
  obtain ⟨γ,hγ⟩ := abs_frob_at (p:=p) Q
  obtain ⟨k,hk,hk',ρ,hρ⟩ := materialize_place (ℓ:=p)
    (show AbsoluteFrob p γ from ⟨Q,hQ,hchar,hγ⟩)
  have hm₀ : m≠0 := by intro hm;exact H.valid.1 (he.trans (by simp [hm]))
  have hm₁ : m≠1 := by intro hm;exact H.valid.2 (he.trans (by simp [hm]))
  let j : AA →+* ℂ := (IsAlgClosed.lift : AA →ₐ[ℚ] ℂ).toRingHom
  let K := FractionRing (PowerSeries k)
  let : CharP K p := CharP.of_ringHom_of_ne_zero
    ((algebraMap (PowerSeries k) K).comp (PowerSeries.C : k →+* PowerSeries k))
    p hpr.out.ne_zero
  let D := over_rational ρ j K (m:=m) (p:=p) (max_lt_iff.mp hΔ).1
  refine prime_identity H he h D (actual_anchor (p:=p) ρ j D hl)
    (store_roots (p:=p) ρ j) (int_cast_large h.2.2.1 hy) (by omega)
    (good_fiber K (hρ.model hm₀ hm₁ hΔ).2)
    hF hs hz hd hc (fun i => (hsize i).1) ?_ hnp
  intro i
  obtain ⟨hden,hnum⟩ := max_lt_iff.mp (hsize i).2
  exact at_old_unit ρ j (starts_pivot V i).1 hden hnum

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end

/-! Good-prime Hecke is derived, not postulated. The existence
of the rationally marked, nonconstant map itself is not proved here. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace ReciprocalSums.EllipticCurves.FrobProof.Triples
open ReciprocalSums.ModularForms.Projector ReciprocalSums.ModularForms.Projector.HeckeSpan UpperHalfPlane Inert
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.Return.Landing
open Filter TateImage Center.Receiver.CM.QSeries ReciprocalSums.Selmer
open scoped Classical

variable {m : ℚ} {b : ℕ → ℚ} {F : ℍ → ℂ} {A : Coord IntCoord}
    {M : ℕ} {L : PeriodPair} {α β : ℂ}
    (H : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))

theorem good_defect (hM : 0<M)
    (h : Chart A (fun z => periodMap H he (F z)))
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0) :
    ∃ T : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], T<p → defect m p F = 0 := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI : Fintype (Orders (freq m F b M)) :=
    (HeckeSpan.finite (m:=m) H.rne hF hs hz).fintype
  obtain ⟨d,hd,hc⟩ := common (m:=m) (F:=F) (b:=b) (M:=M)
  refine ⟨max (toll m F b M d A) M,?_⟩
  intro p _ hp
  exact outside H he h hF hs hz hd hc (max_lt_iff.mp hp).1
    (fun h => (max_lt_iff.mp hp).2.not_ge (Nat.le_of_dvd hM h))

theorem good_eigen (hM : 0<M)
    (h : Chart A (fun z => periodMap H he (F z)))
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0) :
    ∃ D : ℕ, 0<D ∧ Eigen m D (fun z => periodMap H he (F z)) := by
  obtain ⟨T,hT⟩ := good_defect H he hM h hF hs hz
  refine ⟨Nat.factorial T,Nat.factorial_pos T,?_⟩
  intro p hpr hp
  have hl : T<p := lt_of_not_ge (fun ht => hp (Nat.dvd_factorial hpr.out.pos ht))
  refine ⟨1,0,one_ne_zero,Eventually.of_forall (fun z => ?_)⟩
  have e := congrArg (periodMap H he) (congrFun (hT p hl) z)
  simpa only [defect,map_sub,map_sum,map_zsmul,Pi.zero_apply,map_zero,one_smul] using e

theorem marked_source (hM : 0<M)
    (h : Chart A (fun z => periodMap H he (F z)))
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0)
    (hn : ∃ z w, periodMap H he (F z) ≠ periodMap H he (F w)) :
    ∃ K : ℕ, 0<K ∧ 2∣K ∧ M∣K ∧ supports m K ∧
      ∀ N : ℕ, 0<N → K∣N → ∃ δ:ℚ, δ ≠ 0 ∧ AxisPair.Modular (m:=m) H (N^2) 0 δ := by
  obtain ⟨D,hD,hh⟩ := good_eigen H he hM h hF hs hz
  have hi : Invariant M (fun z => periodMap H he (F z)) := by
    intro γ hg z
    exact sub_eq_zero.mp ((map_sub (periodMap H he) _ _).symm.trans
      ((period_kernel H he _).mpr (hF.2 γ hg z)))
  obtain ⟨K,hK,h₂,h₁,_,h₃,h₄⟩ := AxisPair.modular_nonconstant H he hM hD hs
    (fun n _ => ⟨b n,rfl⟩) hn hi hh
  exact ⟨K,hK,h₂,h₁,h₃,h₄⟩

end ReciprocalSums.EllipticCurves.FrobProof.Triples
end
