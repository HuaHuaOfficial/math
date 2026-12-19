import ReciprocalSums.PrimeSelection.CrossPLanding
import ReciprocalSums.LevelStructures.CrossKReduction

/-! Actual reduction at all raised tables, including projective infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1180000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (ι Γ)
open ReciprocalSums.Frobenius (AA ZI)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu (Tables)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return (js raised JFrob)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model coords coords_map coords_sp Ready)
open ReciprocalSums.EllipticCurves.Good (Sp inc drop primitive lift_entry rat_place)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open ReciprocalSums.EllipticCurves.Inert (from_base)
open WeierstrassCurve
open scoped Classical
variable {k:Type} [Field k] (M:Model) {ρ:ZI→+*k} {α β:ℚ} {q N:ℕ}
    {ιc:AA→+*ℂ} {T:Tables ιc N}

theorem full_at {X:Fin 3→AA} {u v:k} {U:Fin 3→k}
    (h:∀i,Sp ρ (X i) (U i))
    (hx:(leg (ι ℚ α) (ι ℚ β)).Nonsingular X) (hu:(leg u v).Nonsingular U) :
    Carries ρ (toPoint (u:=ι ℚ α) (v:=ι ℚ β) X) (toPoint (u:=u) (v:=v) U) := by
  choose w he hg using fun i=>lift_entry (h i)
  have h₀ : inc ρ ∘ w=X := funext he
  have h₁ : drop ρ ∘ w=U := funext hg
  exact ⟨w,by rwa [h₀],by rwa [h₁],by rw [h₀],by rw [h₁]⟩

theorem good_old {u v:k} {r:Fin 2→k} (ha:Sp ρ (ι ℚ α) u) (hb:Sp ρ (ι ℚ β) v)
    (hu:(E u v).Δ≠0) (hr:∀i,Sp ρ (js T i) (r i))
    (hx:Regular M α β T) (hy:Ready M ρ T) :
    (leg u v).Nonsingular (coords M r) := by
  obtain ⟨j,hj⟩ := hy
  have hs := coords_sp M hr
  apply smooth_proj hu _ ⟨j,hj.equiv (hs j)⟩
  obtain ⟨a,ea,eu⟩ := lift_entry ha
  obtain ⟨b,eb,ev⟩ := lift_entry hb
  choose w hw hw' using fun i=>lift_entry (hs i)
  have h₀ : inc ρ ∘ w=coords M (js T) := funext hw
  have h₁ : drop ρ ∘ w=coords M r := funext hw'
  have he : (leg a b).Equation w := by
    rw [←Projective.map_equation _ (f:=inc ρ) (fun _ _ h => Subtype.ext h),
      leg_map _ _ _ ea eb,h₀]
    exact hx.1
  have hd := he.map (drop ρ)
  rwa [leg_map _ _ _ eu ev,h₁] at hd

theorem good_new {u v:k} {r:Fin 2→k}
    (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0) (hr:∀i,Sp ρ (js T i) (r i))
    (hx:(leg (ι ℚ α) (ι ℚ β)).Equation (coords M (js T)))
    (hu:(leg u v).Nonsingular (coords M r)) : Regular M α β T := by
  obtain ⟨i,hi⟩ := primitive hu
  refine smooth_proj hd hx ⟨i,fun h=>hi ?_⟩
  have hs := coords_sp M hr i
  rw [h] at hs
  exact hs.unique (Sp.zero ρ)

variable [Fact q.Prime] [CharP k q] (hq:2<q) (hn:¬q∣N)
    {γ:Γ ℚ} {f:Geom α β→+fiber α β q k}

theorem frobenius_image (hd:(E (ι ℚ α) (ι ℚ β)).Δ≠0) (hm:max α.den β.den<q)
    (hf:(E (muBar α q) (muBar β q)).Δ≠0) (red:Reduction α β q ρ γ f)
    (hs:JFrob T hq hn ρ) (hx:Regular M α β T) (hu:Ready M ρ T)
    (he:∀l,(leg (ι ℚ α) (ι ℚ β)).Equation (coords M (js (raised T hq hn l)))) :
    ∀l,Regular M α β (raised T hq hn l) ∧
      f (image M α β (raised T hq hn l)) =
        Series.power k (muBar α q) (muBar β q) (f (image M α β T)) := by
  obtain ⟨r,hr,hr'⟩ := hs
  let φ:=_root_.frobenius k q
  have hb:=good_old M (rat_place (m:=α) ρ (max_lt_iff.mp hm).1)
    (rat_place (m:=β) ρ (max_lt_iff.mp hm).2) (good_fiber k hf) hr hx hu
  have hg:=(red.carries (image M α β T)).unique (full_at (coords_sp M hr) hx hb)
  obtain ⟨hb',hg'⟩:=project_map φ (from_base k (muBar α q)) (from_base k (muBar β q)) hb
  rw [coords_map] at hb' hg'
  intro l
  have hs' : ∀i,Sp ρ (js (raised T hq hn l) i) ((φ ∘ r) i) := hr' l
  have hy:=good_new M hd hs' (he l) hb'
  refine ⟨hy,?_⟩
  rw [hg]
  exact ((red.carries (image M α β (raised T hq hn l))).unique
    (full_at (coords_sp M hs') hy hb')).trans hg'

end ReciprocalSums.CrossPrime.Triad
