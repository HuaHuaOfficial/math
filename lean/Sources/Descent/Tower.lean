import ReceiverOrbit

/-! Detection of genuine Kummer classes along an arbitrary nonzero integral
tower. This does not assert that the tower exists or passes the test. -/

noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}

abbrev towerLevel {S : Type} [AddCommGroup S] (g : Tate S) (n : ℕ) : S :=
  g (dyadicModuleEquiv (denominator n))

theorem level_shift {S : Type} [AddCommGroup S] (g : Tate S) (n k : ℕ) :
    (2:ℕ)^k • towerLevel g (n+k) = towerLevel g n := by
  unfold towerLevel
  rw [←map_nsmul,←map_nsmul,denominator_shift]

/-- vanishing of the genuine Sha obstruction suffices to split the
restriction of an *arbitrary* Selmer class after taking the diagonal. -/
theorem splits_diagonal (h : Subsingleton (ShaPrimary m)) (x : (ordinary m).Sel) :
    Splits (ordinary m) χ
      ((ordinary m).shapiro χ (((ordinary m).diag χ).onSel x)) := by
  obtain ⟨f,rfl⟩ := (ordinary m).cls_surj x
  have hz := (toShaPrimary_zero _).mp
    (h.elim (toShaPrimary m (ordinaryClass m f)) 0)
  change forgetPrimary m (primaryClass m (originalCycles m f)) = 0 at hz
  rw [forget_class,cl_zero_iff] at hz
  obtain ⟨P,hP⟩ := hz
  rw [System.Map.onSel_cls,System.shapiro_cls,splits_rep]
  refine ⟨P,funext fun τ => ?_⟩
  let R : (ordinary m).A := P
  change (ordinary m).hdiff χ R τ = _
  rw [System.hdiff_apply,System.restrict_apply]
  by_cases ht : χ τ = 1
  · rw [ite_eq_left ht,ite_eq_left ht]
    exact hP τ
  rw [ite_eq_right ht,ite_eq_right ht]

/-- Projectors at the true integral level cost exactly one halving of
the *argument*. It would be incorrect simply to cancel 2 on Selmer. -/
theorem splits_tate (h : Subsingleton (ShaPrimary m)) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    (g : Tate ((ordinary m).HSel χ)) (u : DyadicModule) :
    Splits (ordinary m) χ (g u) := by
  obtain ⟨G,rfl⟩ := ((ordinary m).shapiroTate χ hσ).surjective g
  obtain ⟨v,rfl⟩ := dyadic_div (Nat.cast_ne_zero.mpr (show (2:ℕ)≠0 by decide)) u
  have hf : ((ordinary m).atr χ).onSel.comp G = 0 := ht.elim _ _
  have he : ((ordinary m).atr χ).onSel (G v) = 0 :=
    congrArg (fun H : Tate (twistSystem m χ).Sel => H v) hf
  change Splits (ordinary m) χ ((ordinary m).shapiro χ (G _))
  rw [Nat.cast_smul_eq_nsmul,map_nsmul,←(ordinary m).projectors χ,he,map_zero,add_zero]
  exact splits_diagonal h _

/-- Exact level criterion for a fixed arbitrary nonzero tower. -/
theorem one_level_iff (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {g : Tate ((ordinary m).HSel χ)} (hg : g ≠ 0) :
    (∃ n, towerLevel g n ≠ 0 ∧ Splits (ordinary m) χ (towerLevel g n)) ↔
      Subsingleton (ShaPrimary m) := by
  constructor
  · rintro ⟨_,hn,hx⟩
    exact (test_iff_sha s hσ ht).mp ⟨_,hn,hx⟩
  intro h
  by_contra hn
  apply hg
  apply tate_ext
  intro n
  change towerLevel g n = 0
  exact by_contradiction fun hne => hn ⟨n,hne,splits_tate h hσ ht g _⟩

/-- The obstruction may be tested on moving finite extensions.
The loss exponent need not be fixed. An arbitrary nonzero odd factor is
harmless because the restricted group is two-primary. -/
def DefectTest (g : Tate ((ordinary m).HSel χ)) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (f : (ordinary m).hcycles χ)
    (U : Subgroup χ.ker) (_ : U.FiniteIndex) (q : ℕ),
    Odd q ∧ U.index ∣ q * 2^k ∧ (ordinary m).hcls χ f = towerLevel g (n+k) ∧
    OnSubgroup f U

theorem odd_regular {S : Type} [AddCommGroup S] (h : TwoPrimary S)
    {q : ℕ} (hq : Odd q) {x : S} (hx : q • x = 0) : x = 0 := by
  obtain ⟨n,hn⟩ := h x
  obtain ⟨a,ha⟩ := hq
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    have hu : (2:ℕ) • x = 0 := ih (by rw [smul_comm,hx,smul_zero])
      (by rw [←mul_smul,←pow_succ,hn])
    rw [ha,add_smul,one_smul,mul_comm,mul_smul,hu,smul_zero,zero_add] at hx
    exact hx

theorem defect_forces_splitting {g : Tate ((ordinary m).HSel χ)}
    (h : DefectTest g) (hg : g ≠ 0) : Test m χ := by
  by_contra hn
  apply hg
  apply tate_ext
  intro n
  obtain ⟨k,f,U,hU,q,hq,hd,he,hs⟩ := h n
  have hz : U.index • (ordinary m).hcls χ f = 0 := by
    by_contra hne
    exact hn (test_of_subgroup hs hne)
  have hz' : (q * 2^k) • (ordinary m).hcls χ f = 0 := by
    obtain ⟨l,hl⟩ := hd
    rw [hl,mul_comm,mul_smul,hz,smul_zero]
  rw [he,mul_smul,level_shift] at hz'
  exact odd_regular ((ordinary m).hprimary χ) hq hz'

theorem defect_iff_sha (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {g : Tate ((ordinary m).HSel χ)} (hg : g ≠ 0) :
    DefectTest g ↔ Subsingleton (ShaPrimary m) := by
  refine ⟨fun h => (test_iff_sha s hσ ht).mp (defect_forces_splitting h hg),?_⟩
  intro h n
  obtain ⟨f,he,R,hR⟩ := splits_tate h hσ ht g (dyadicModuleEquiv (denominator n))
  refine ⟨0,f,⊤,inferInstance,1,by decide,by simp,he,R,?_⟩
  intro a _
  have hh := congrFun hR a.val
  rw [System.hdiff_apply,ite_eq_left (show χ a.val = 1 from a.property)] at hh
  exact hh

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.splits_diagonal
#print axioms DotsCurve.Center.Receiver.splits_tate
#print axioms DotsCurve.Center.Receiver.one_level_iff
#print axioms DotsCurve.Center.Receiver.defect_forces_splitting
#print axioms DotsCurve.Center.Receiver.defect_iff_sha
