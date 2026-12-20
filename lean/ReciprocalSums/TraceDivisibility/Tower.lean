import ReciprocalSums.TraceDivisibility.APoint

/-! For every fixed odd relative degree tower, a *single* Legendre
point with unexceptional relative norm gives exactly the desired rank.
The forward implication does not require odd relative degree. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical

lemma branch_back {k : Type*} [Field k] {m a b : k} (ha : a≠0) (hb : b≠0)
    {n : ℕ} (ho : Odd n) (h : Branch m (a^n) (b^n)) : Branch m a b := by
  obtain ⟨d,rfl⟩ := ho
  have step (u v : k) (hv : v≠0) (hp : IsSquare (u/v^(2*d+1))) : IsSquare (u/v) := by
    have ht := hp.mul (IsSquare.sq (v^d))
    rw [show u/v^(2*d+1)*(v^d)^2=u/v by
      rw [pow_succ,mul_comm 2 d,pow_mul]
      field_simp] at ht
    exact ht
  have pull (v : k) (hv : v≠0) (hp : IsSquare (v^(2*d+1))) : IsSquare v := by
    have ht := hp.div (IsSquare.sq (v^d))
    rw [pow_succ,mul_comm 2 d,pow_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hv))] at ht
    exact ht
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact .inl ⟨pull _ ha x,pull _ hb y⟩
  · exact .inr (.inl ⟨step _ _ ha x,step _ _ hb y⟩)
  · exact .inr (.inr (.inl ⟨pull _ ha x,step _ _ hb y⟩))
  exact .inr (.inr (.inr ⟨step _ _ ha x,step _ _ hb y⟩))

variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}
variable (L : Type*) [Field L] [Algebra (cutField χ) L] [FiniteDimensional (cutField χ) L]

def RelTest (m : ℚ) : Prop :=
  ∃ x y : L,x≠0 ∧ x≠1 ∧ y^2=x*(x-1)*(x-algebraMap (cutField χ) L (fieldParam χ m)) ∧
    ¬Branch (fieldParam χ m) (Algebra.norm (cutField χ) x) (Algebra.norm (cutField χ) (x-1))

theorem relative_to_rank (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (hT : RelTest (χ:=χ) L m) : RankHere m := by
  obtain ⟨x,y,hx,hx',hy,hb⟩ := hT
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  exact relative_rank s h hd (Algebra.norm_ne_zero_iff.mpr hx)
    (Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx'))
    (ReciprocalSums.Diophantine.Trace.Pair.norm_x hn hl hx hx' hy) hb

theorem relative_iff (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (ho : Odd (Module.finrank (cutField χ) L)) :
    RelTest (χ:=χ) L m ↔ RankHere m := by
  refine ⟨relative_to_rank L s h hd,?_⟩
  intro hr
  obtain ⟨x,y,hx,hx',hy,hb⟩ := (point_iff s h hd).mpr hr
  let j := algebraMap (cutField χ) L
  refine ⟨j x,j y,(map_ne_zero_iff _ j.injective).mpr hx,?_,?_,?_⟩
  · rw [←map_one j]
    exact j.injective.ne hx'
  · simpa only [map_pow,map_mul,map_sub,map_one] using congrArg j hy
  · rw [←map_one j,←map_sub]
    unfold j
    rw [Algebra.norm_algebraMap, Algebra.norm_algebraMap]
    exact mt (branch_back hx (sub_ne_zero.mpr hx') ho) hb

end ReciprocalSums.TraceDivisibility
