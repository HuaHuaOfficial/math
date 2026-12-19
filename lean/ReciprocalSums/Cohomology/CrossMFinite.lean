import ReciprocalSums.Cohomology.CrossMHeight
import ReciprocalSums.LevelStructures.CrossKPrimary
import ReciprocalSums.Diophantine.SubfieldKummer
import ReciprocalSums.QuadraticOrders.OrderCut

/-! Vanishing on the cut yields division modulo torsion over that same number field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ReciprocalSums.CrossPrime.Triad
open G5.CTSk ReciprocalSums.EllipticCurves.Center WeierstrassCurve IntermediateField AddCommGroup
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts)
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
variable {α β:ℚ} {χ : Quad ℚ} {p : ℕ}

def fromCut (χ:Quad ℚ) (α β:ℚ) :
    Points (fieldParam χ α) (fieldParam χ β) →+ Geom α β :=
  pointHom (cutField χ).val.toRingHom
    (model_map (α:=fieldParam χ α) (β:=fieldParam χ β) (cutField χ).val.toRingHom rfl rfl)

theorem fromCut_zero (Q : Points (fieldParam χ α) (fieldParam χ β))
    (h : fromCut χ α β Q=0) : Q=0 := by
  cases Q with
  | zero => rfl
  | some x y hx =>
    change Affine.Point.some _ _ _ = (0:Geom α β) at h
    cases h

theorem fromCut_lift (P:Geom α β)
    (hP:∀g:cutGroup χ,(diagram α β).ρ g.val P=P) :
    ∃ Q:Points (fieldParam χ α) (fieldParam χ β), fromCut χ α β Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hx =>
    have fixed (σ:Γ ℚ) (h:σ ∈ cutGroup χ) : σ x=x ∧ σ y=y := by
      have e : act (stable α β) σ (.some x y hx)=.some x y hx := hP ⟨σ,h⟩
      erw [act_some,Affine.Point.some.injEq] at e
      exact e
    let u : cutField χ := ⟨x,(mem_fixedField_iff _ _).mpr (fun σ h => (fixed σ h).1)⟩
    let v : cutField χ := ⟨y,(mem_fixedField_iff _ _).mpr (fun σ h => (fixed σ h).2)⟩
    exact ⟨.some u v ((nonsingular (cutField χ).val.toRingHom u v
      (model_map (α:=fieldParam χ α) (β:=fieldParam χ β) (cutField χ).val.toRingHom rfl rfl)).mp hx),rfl⟩

private theorem aux {F:Type} [Field F] [NumberField F] [d:DecidableEq F] {W : Affine F} [W.IsElliptic]
    (P:W.Point) (h : ∀ n:ℕ, ∃ Q:W.Point, IsOfFinAddOrder ((2:ℕ)^n • Q-P)) :
    IsOfFinAddOrder P := by
  rw [Subsingleton.elim d (fun a b:F => Classical.propDecidable (a=b))] at h ⊢
  exact root_mod_torsion P h

theorem fixed_torsion (ha:α≠0) (hb:β≠0) (hab:α≠β) (hχ:Cuts (-(p:ℚ)) χ) {P:Geom α β}
    (hP:∀g:cutGroup χ,(diagram α β).ρ g.val P=P) (hk:(diagram α β).HKummer χ P 0) :
    IsOfFinAddOrder P := by
  let D := diagram α β
  let : NumberField (cutField χ) := ReciprocalSums.QuadraticOrders.cut_number_field hχ
  have inj := (algebraMap ℚ (cutField χ)).injective
  let : (E (fieldParam χ α) (fieldParam χ β)).IsElliptic :=
    elliptic ((map_ne_zero_iff _ inj).mpr ha) ((map_ne_zero_iff _ inj).mpr hb) (inj.ne hab)
  obtain ⟨U,hU⟩ := fromCut_lift P hP
  suffices t : IsOfFinAddOrder U by
    rw [←hU]
    obtain ⟨n,hn,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,?_⟩
    rw [←map_nsmul,he,map_zero]
  refine aux (W:=E (fieldParam χ α) (fieldParam χ β)) U ?_
  intro n
  obtain ⟨R,f,hR,hf,hx⟩ := hk n
  obtain ⟨B,hB,hb'⟩ := (D.hcls_zero χ f).mp hx
  have hv (g:cutGroup χ) : D.ρ g.val (R-B)=R-B := by
    have eq := congrFun (hb'.trans hf) g.val
    rw [D.hdiff_apply,D.hdiff_apply,if_pos (show χ g.val=1 from g.property),
      if_pos (show χ g.val=1 from g.property)] at eq
    rw [map_sub]
    calc
      _ = (D.ρ g.val R-R)-(D.ρ g.val B-B)+(R-B) := by abel
      _ = _ := by rw [eq,sub_self,zero_add]
  obtain ⟨Q,hQ⟩ := fromCut_lift (α:=α) (β:=β) (R-B) hv
  obtain ⟨k,hk'⟩ := mem_primaryComponent.mp hB
  refine ⟨Q,isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(2:ℕ)^k,by positivity,?_⟩⟩
  apply fromCut_zero (χ:=χ) (α:=α) (β:=β)
  rw [map_nsmul,map_sub,map_nsmul,hU,hQ,smul_sub ((2:ℕ)^n) R B,hR,sub_sub_cancel_left,
      smul_neg,smul_comm,hk',smul_zero,neg_zero]

end ReciprocalSums.CrossPrime.Triad
