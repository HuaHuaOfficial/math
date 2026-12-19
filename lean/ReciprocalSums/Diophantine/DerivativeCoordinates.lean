import ReciprocalSums.Diophantine.GeometricReduction
/-! Evaluation at a chosen inertia lift and at the Frobenius square.
The norm and residual CM congruence are hypotheses, not conclusions. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {m : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom m} {L : Subgroup (cutGroup χ)}
    {f : Geom m →+ fiber m ℓ k} {c b : L → Geom m}
    {σ g : L}

theorem square_reduce (red : Reduction m ℓ ρ γ f) {h : cutGroup χ}
    (hh : h.val=γ^2) (X : Geom m) :
    f (move m h X) = frob k (muBar m ℓ) (frob k (muBar m ℓ) (f X)) := by
  change f (act m h.val X)=_
  rw [hh,pow_two,act_mul,red.frobenius,red.frobenius]

theorem finite_formula (red : Reduction m ℓ ρ γ f) (hg : g.val.val=γ^2)
    (hc : Descent X Q a L c) (hX : move m g.val X=X) :
    f (c g)=(4:ℕ) • Inert.delta (frob k (muBar m ℓ)) (f Q) := by
  rw [hc.upstairs hX,map_sub,square_reduce red hg,map_nsmul,map_nsmul,map_nsmul,
    Inert.delta,smul_sub]

theorem singular_formula (red : Reduction m ℓ ρ γ f)
    (hσ : Inertia ρ σ.val.val)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b)
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move m (σ.val^(ℓ+1)) Y=Y)
    (htrace : orbitTrace σ.val (ℓ+1) Y=pointTrace m ℓ • X)
    (hred : f Y=frob k (muBar m ℓ) (f X))
    {r s : ℤ} (hr : (ℓ:ℤ)+1=2^a*r) (hs : pointTrace m ℓ=2^a*s) :
    f (b σ)=(4:ℕ) • scaled (frob k (muBar m ℓ)) r s (f X) := by
  have hi : f (move m σ.val Z)=f Z := red.inertia _ hσ Z
  have hp : ((ℓ+1:ℕ):ℤ)=2^a*r := by push_cast;exact hr
  rw [hb.formula σ _ (point_correction hX hY hperiod htrace hp hs),map_nsmul,
    map_sub,map_sub,map_sub,map_zsmul,map_zsmul,hi,sub_self,zero_sub,neg_sub,hred,scaled]

end ReciprocalSums.EllipticCurves.Derivative
/-! The transverse vanishing in (K), at full precision.
Only the inertia and dihedral actions plus the extra digit in
the inert congruence are needed; no endomorphism relation. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Selmer Center WeierstrassCurve TateImage Inert Good
open scoped Classical

variable {k : Type} [Field k] {ρ : ZI →+* k}
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ] {γ : Γ ℚ}
    {m : ℚ} {χ : Quad ℚ} {a : ℕ}
    {X Y Q Z : Geom m} {L : Subgroup (cutGroup χ)}
    {f : Geom m →+ fiber m ℓ k} {c b : L → Geom m}
    {σ g : L}


open Finset

omit [Fact ℓ.Prime] in
theorem weighted_divisor (hd : 2^(a+1) ∣ ℓ+1) :
    2^a ∣ ∑ j ∈ range (ℓ+1), j := by
  have he := sum_range_id_mul_two (ℓ+1)
  rw [pow_succ] at hd
  have ht : 2^a*2 ∣ (∑ j ∈ range (ℓ+1), j)*2 := by
    rw [he]
    exact dvd_mul_of_dvd_left hd _
  exact (Nat.dvd_of_mul_dvd_mul_right (by decide : 0<2) ht)

theorem red_diff (red : Reduction m ℓ ρ γ f) {σ : cutGroup χ} (hσ : Inertia ρ σ.val)
    (Y : Geom m) :
    f (diffPoint σ (ℓ+1) Y)=(∑ j ∈ range (ℓ+1), j) • f Y := by
  have hi (j : ℕ) : f (move m (σ^j) Y)=f Y := by
    induction j with
    | zero => rw [pow_zero,move_one]
    | succ j ih =>
      rw [pow_succ',move_mul]
      exact (red.inertia _ hσ _).trans ih
  rw [diffPoint,map_sum,Finset.sum_smul]
  exact sum_congr rfl fun j _ => by rw [map_nsmul,hi]

theorem transverse (red : Reduction m ℓ ρ γ f) (hg : g.val.val=γ^2)
    (hσ : Inertia ρ σ.val.val) (hd : 2^(a+1) ∣ ℓ+1)
    (hi : IdentityAt (frob k (muBar m ℓ)) a)
    (hY : move m g.val Y=Y)
    (hP : move m g.val (diffPoint σ.val (ℓ+1) Y)=diffPoint σ.val (ℓ+1) Y)
    (hb : Descent (diffPoint σ.val (ℓ+1) Y) Z a L b) :
    b g=0 := by
  let F := frob k (muBar m ℓ)
  have hf : F (F (f Y))=f Y := (square_reduce red hg Y).symm.trans (congrArg f hY)
  obtain ⟨r,hr⟩ := weighted_divisor hd
  have ht : (2^a:ℕ) • (f Z-r • f Y)=0 := by
    rw [smul_sub,←map_nsmul,hb.division,red_diff red hσ,hr,mul_smul,sub_self]
  have he : F (F (f Z))=f Z := by
    have he' : F (F (f Z-r • f Y))=f Z-r • f Y := hi _ ht
    rw [map_sub,map_nsmul,map_sub,map_nsmul,hf,sub_left_inj] at he'
    exact he'
  apply red.special.inj_tors a (hb.torsion g)
  rw [finite_formula red hg hb hP,Inert.delta,he,sub_self,smul_zero]

end ReciprocalSums.EllipticCurves.Derivative
