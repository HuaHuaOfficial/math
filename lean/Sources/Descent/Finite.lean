import DotsQuadraticData

/-! A single finite-level certificate for the genuine quadratic Selmer receiver.
No Tate generator, rational point, quadratic-field point, or Sha finiteness is
required as part of a certificate. Producing a certificate is not asserted. -/

noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}
variable {D : System}

/-- Vanishing only after allowing arbitrary geometric primitives. -/
def Splits (D : System) (χ : Quad ℚ) (x : D.HSel χ) : Prop :=
  ∃ f : D.hcycles χ, D.hcls χ f = x ∧ ∃ R : D.A, D.hdiff χ R = f.val

theorem splits_rep (f : D.hcycles χ) :
    Splits D χ (D.hcls χ f) ↔ ∃ R : D.A, D.hdiff χ R = f.val := by
  constructor
  · rintro ⟨g,he,R,hR⟩
    have hz : D.hcls χ (f-g) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨P,_,hP⟩ := (D.hcls_zero χ _).mp hz
    exact ⟨P+R,by rw [map_add,hP,hR]; exact sub_add_cancel f.val g.val⟩
  rintro ⟨R,hR⟩
  exact ⟨f,rfl,R,hR⟩

theorem split_iff_level (x : D.HSel χ) :
    Splits D χ x ↔
    ∃ (n : ℕ) (P : D.A), (∀ τ, χ τ = 1 → D.ρ τ P = P) ∧ D.HLevel χ P n x := by
  constructor
  · rintro ⟨f,rfl,R,hR⟩
    obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.2.1
    have he : D.hdiff χ ((2:ℕ)^n • R) = 0 := by rw [map_nsmul,hR,hn]
    refine ⟨n,_,?_,R,f,rfl,hR.symm,rfl⟩
    intro τ ht
    have hu := congrFun he τ
    rw [D.hdiff_apply,ite_eq_left ht] at hu
    exact sub_eq_zero.mp hu
  rintro ⟨n,P,_,R,f,_,hR,rfl⟩
  exact ⟨f,rfl,R,hR.symm⟩

/-- Only ONE nonzero finite class is needed; it need not be the trace
of a mod-two generator (the integral trace could have even index). -/
def Test (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ x : (ordinary m).HSel χ, x ≠ 0 ∧ Splits (ordinary m) χ x

theorem trace_from_level (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {x : (ordinary m).HSel χ} (hn : x ≠ 0) (hs : Splits (ordinary m) χ x) :
    ∃ (n : ℕ) (P : overQuadratic m χ) (T : Points m),
      (ordinary m).HLevel χ P.val n x ∧
      base m T = P.val + act m σ P.val ∧ ¬IsOfFinAddOrder T := by
  obtain ⟨n,P,hP,hx⟩ := (split_iff_level _).mp hs
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-⟩ := s.gates
  let U : overQuadratic m χ := ⟨P,hP⟩
  have hu := paired_fixed hσ U
  obtain ⟨g,hg,_⟩ := pairKummer_exists hp.ne' hq.ne hu
  obtain ⟨T,hT⟩ := trace_point hu
  refine ⟨n,U,T,hx,hT,fun hf => hn ?_⟩
  have hz : g = 0 := by
    apply trace_tate_injective ht
    rw [map_zero]
    exact (trace_kummer hp.ne' hq.ne hg hT).trans ((pointTate_zero hp.ne' hq.ne T).mpr hf)
  rw [hx.unique (System.Kummer.restrict hg n),hz]
  exact map_zero ((ordinary m).shapiro χ)

theorem Test.nontorsion (h : Test m χ) (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    ∃ T : Points m, ¬IsOfFinAddOrder T := by
  obtain ⟨_,hn,hx⟩ := h
  obtain ⟨_,_,T,_,_,hT⟩ := trace_from_level s hσ ht hn hx
  exact ⟨T,hT⟩

/-- Conversely rational points give nonzero quadratic tests. -/
theorem quadratic_of_rational (s : Sample K ε m) (hσ : χ σ ≠ 1)
    {T : Points m} (hT : ¬IsOfFinAddOrder T) :
    ∃ g : Tate ((ordinary m).HSel χ), g ≠ 0 ∧
      (ordinary m).HKummer χ (base m T) g := by
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-⟩ := s.gates
  let U : overQuadratic m χ := ⟨base m T,fun τ _ => act_base τ T⟩
  obtain ⟨g,hg,_⟩ := pairKummer_exists hp.ne' hq.ne (paired_fixed hσ U)
  refine ⟨_,?_,System.Kummer.restrict hg⟩
  have he : base m (T+T) = ((ordinary m).tr χ).f (U.val,act m σ U.val) := by
    change base m (T+T) = base m T + act m σ (base m T)
    rw [act_base]
    exact onPoints_add _ _ _ _
  intro hz
  have hg0 : g = 0 := by
    apply ((ordinary m).shapiroTate χ hσ).injective
    rw [map_zero]
    exact hz
  have hk := trace_kummer hp.ne' hq.ne hg he
  rw [hg0] at hk
  have ht := (pointTate_zero hp.ne' hq.ne (T+T)).mp
    (hk.symm.trans (AddMonoidHom.ext fun _ => map_zero (traceSel m χ)))
  rw [←two_nsmul] at ht
  exact hT (ht.of_nsmul (by decide))

theorem test_iff_rank (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    Test m χ ↔ finrank ℤ (Points m) = 1 := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,he,-⟩ := s.gates
  refine ⟨fun h => he.mpr (h.nontorsion s hσ ht),fun hr => ?_⟩
  obtain ⟨T,hT⟩ := he.mp hr
  obtain ⟨g,hg,hk⟩ := quadratic_of_rational s hσ hT
  by_contra hn
  apply hg
  apply tate_ext
  intro n
  change _ = 0
  by_contra hne
  obtain ⟨R,f,_,hf,he⟩ := hk n
  exact hn ⟨_,hne,f,he,R,hf.symm⟩

theorem test_iff_sha (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    Test m χ ↔ Subsingleton (ShaPrimary m) := by
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,-⟩ := s.gates
  exact (test_iff_rank s hσ ht).trans (sha_primary_iff_rank hp.ne' hq.ne h8).symm

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.splits_rep
#print axioms DotsCurve.Center.Receiver.split_iff_level
#print axioms DotsCurve.Center.Receiver.trace_from_level
#print axioms DotsCurve.Center.Receiver.Test.nontorsion
#print axioms DotsCurve.Center.Receiver.quadratic_of_rational
#print axioms DotsCurve.Center.Receiver.test_iff_rank
#print axioms DotsCurve.Center.Receiver.test_iff_sha
