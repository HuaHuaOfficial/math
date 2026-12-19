import ReciprocalSums.LevelStructures.CrossKTheta
import ReciprocalSums.LevelStructures.CrossKFrob

/-! Coefficients in the local ring, detection in the geometric function field.
Each odd prime sees the trace on the actual model, not a naked Legendre trace. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Jacobi.Germ
open PowerSeries WeierstrassCurve ReciprocalSums.EllipticCurves.Inert
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Germ (raise from_reduction euler)
open Series (power)
open scoped Classical

variable {R K:Type} [CommRing R] [IsDomain R] [Field K] {l m:R}
    {p:ℕ} [fp:Fact p.Prime] [CharP K p]
    (π:R→+*ZMod p) (j:(ZMod p)⟦X⟧→+*K) (hj:Function.Injective j)
    {u v:ZMod p} (hl:j (C (π l))=subfield K u) (hm:j (C (π m))=subfield K v)
    (hΔ:(E (subfield K u) (subfield K v)).Δ≠0)

theorem read_frob (g:Germ l m) :
    readAt π j hl hm hΔ (g.shift p fp.out.ne_zero)=
      power K u v (readAt π j hl hm hΔ g) := by
  have eu:j ((g.shift p fp.out.ne_zero).red π).u=(j (g.red π).u)^p:=raise π j g.u
  have ev:j ((g.shift p fp.out.ne_zero).red π).v=(j (g.red π).v)^p:=raise π j g.v
  unfold readAt
  by_cases ht:j (g.red π).u=0
  · rw [(point_zero _ _).mpr ht,map_zero,point_zero,eu,ht,zero_pow fp.out.ne_zero]
  have ht':j ((g.shift p fp.out.ne_zero).red π).u≠0:=by rw [eu];exact pow_ne_zero p ht
  rw [point,dite_eq_right ht',point,dite_eq_right ht]
  apply (Affine.Point.some.injEq ..).mpr
  change _=(1/(j (g.red π).u)^2)^p ∧ _=(j (g.red π).v/(j (g.red π).u)^3)^p
  rw [eu,ev,div_pow,div_pow,one_pow,pow_right_comm _ 2 p,pow_right_comm _ 3 p]
  exact ⟨rfl,rfl⟩


include hj hl hm hΔ in
theorem counted_zero [IsAlgClosed K] (hp:2<p) (hd:(E u v).Δ≠0) (g:Germ l m) :
    PowerSeries.map π (g.defect p fp.out.ne_zero (Series.trace u v)).u = 0 := by
  rw [←read_zero π j hj hl hm hΔ]
  unfold defect
  rw [read_plus π j hj,read_plus π j hj,read_opp,read_mult π j hj,read_times π j hj,
    read_frob,read_frob,Series.counted_power hp hd,add_neg_cancel]

theorem actual_zero (hp:2<p) (hu:π l=u) (hv:π m=v) (hd:(E u v).Δ≠0) (g:Germ l m) :
    PowerSeries.map π (g.defect p fp.out.ne_zero (Series.trace u v)).u=0:=by
  let L:=FractionRing (PowerSeries (ZMod p))
  let i:=algebraMap (PowerSeries (ZMod p)) L
  let _ : CharP L p:=CharP.of_ringHom_of_ne_zero (i.comp C) p fp.out.ne_zero
  let F:=AlgebraicClosure L
  let b:(ZMod p)⟦X⟧→+*F:=(algebraMap L F).comp i
  have hj:Function.Injective b:=(algebraMap L F).injective.comp (IsFractionRing.injective _ _)
  have he (x:ZMod p):b (C x)=subfield F x:=
    DFunLike.congr_fun (Subsingleton.elim (b.comp C) (subfield F (ℓ:=p))) _
  have hd':(E (subfield F u) (subfield F v)).Δ≠0:=by
    have hy:subfield F ((E u v).Δ)≠0:=
      (map_ne_zero_iff _ (subfield F (ℓ:=p)).injective).mpr hd
    simpa only [discriminant,map_mul,map_sub,map_pow,map_one,map_ofNat] using hy
  exact counted_zero π b hj (by rw [hu,he]) (by rw [hv,he]) hd' hp hd g

variable [CharZero R]
theorem true_euler (hp:2<p) (π:R→+*ZMod p)
    (ker:∀a:R,π a=0→(p:R)∣a) (h₂:IsUnit (2:R))
    (div:∀j:ℕ,(j+1:R)∣(p:R)^j) (hu:π l=u) (hv:π m=v) (hd:(E u v).Δ≠0)
    (g:Germ l m) (n:ℕ) :
    (n:R) ∣ coeff n (euler p fp.out.ne_zero (Series.trace u v) (θ g)) := by
  have h:=actual_zero π hp hu hv hd g
  have hd':=θ_div _ h₂ _ div (from_reduction π ker _ h) n
  rw [θ_defect,coeff_C_mul] at hd'
  obtain ⟨b,hb⟩:=hd'
  rw [mul_assoc] at hb
  exact ⟨b,mul_left_cancel₀ (Nat.cast_ne_zero.mpr fp.out.ne_zero) hb⟩

end ReciprocalSums.CrossPrime.Triad.Jacobi.Germ
