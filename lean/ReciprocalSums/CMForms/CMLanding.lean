import ReciprocalSums.CMForms.CMJOrbit

/-! Transport a homogeneous triple of integer polynomials in the
two actual j-invariants to the fixed target Legendre curve. The triples
on fresh neighbours need satisfy only the equation, not nonvanishing.
The latter, Galois covariance and the Frobenius relation are derived.
No existence of the modular map or its Hecke normalization is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.TameLine
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.TateImage WeierstrassCurve Velu
open scoped Classical

abbrev Model := Fin 3 → MvPolynomial (Fin 2) ℤ
variable {k F G : Type} [Field k] [CommRing F] [CommRing G] (M : Model)
variable {ρ : ZI →+* k} {m : ℚ} {q N : ℕ} [Fact q.Prime] [CharP k q]
    {ιc : AA →+* ℂ} {T : Tables ιc N}

def coords (v : Fin 2 → F) : Fin 3 → F :=
  fun i => MvPolynomial.eval₂Hom (Int.castRingHom F) v (M i)

theorem coords_map (g : F →+* G) (v : Fin 2 → F) :
    g ∘ coords M v = coords M (g ∘ v) := by
  funext i
  rw [Function.comp_apply,coords,MvPolynomial.map_eval₂Hom,
    Subsingleton.elim (g.comp (Int.castRingHom F)) (Int.castRingHom G)]
  rfl

theorem coords_sp {v : Fin 2 → AA} {u : Fin 2 → k}
    (h : ∀ i, Sp ρ (v i) (u i)) : ∀ i, Sp ρ (coords M v i) (coords M u i) := by
  choose w he hg using fun i => lift_entry (h i)
  rw [←show inc ρ ∘ w=v from funext he,←show drop ρ ∘ w=u from funext hg,
    ←coords_map,←coords_map]
  exact fun i => spec ρ _

def image (m : ℚ) (T : Tables ιc N) : Geom m :=
  toPoint (coords M (js T))

def Regular (m : ℚ) (T : Tables ιc N) : Prop :=
  (leg (ι ℚ m)).Nonsingular (coords M (js T))

def Ready (ρ : ZI →+* k) (T : Tables ιc N) : Prop :=
  ∃ i, UnitAt ρ (coords M (js T) i)

theorem away {S : Type} [Fintype S] (D : S → Tables ιc N)
    (h : ∀ s, Regular M m (D s)) :
    ∃ B : ℕ, ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q]
      (ρ : ZI →+* k), ∀ s, Ready M ρ (D s) := by
  choose i hi using fun s => primitive (h s)
  let a : S → AA := fun s => coords M (js (D s)) (i s)
  obtain ⟨B,hB⟩ := finite_units (Finset.univ.image a)
  exact ⟨B,fun q hq k _ _ ρ s =>
    ⟨i s,hB q hq k ρ (a s) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hi s)⟩⟩

theorem full {m : ℚ} {X : Fin 3 → AA} {u : k} {U : Fin 3 → k}
    (h : ∀ i, Sp ρ (X i) (U i))
    (hx : (leg (ι ℚ m)).Nonsingular X) (hu : (leg u).Nonsingular U) :
    Carries ρ (toPoint (v:=ι ℚ m) X) (toPoint (v:=u) U) := by
  choose v he hg using fun i => lift_entry (h i)
  have h₀ : inc ρ ∘ v=X := funext he
  have h₁ : drop ρ ∘ v=U := funext hg
  exact ⟨v,by rwa [h₀],by rwa [h₁],by rw [h₀],by rw [h₁]⟩

theorem good_old {u : k} {r : Fin 2 → k} (hh : Sp ρ (ι ℚ m) u)
    (hu : (E u).Δ≠0) (hr : ∀ i, Sp ρ (js T i) (r i))
    (hx : Regular M m T) (hy : Ready M ρ T) :
    (leg u).Nonsingular (coords M r) := by
  obtain ⟨j,hj⟩ := hy
  have hs := coords_sp M hr
  apply smooth_proj hu _ ⟨j,hj.equiv (hs j)⟩
  obtain ⟨v,hv,hv'⟩ := lift_entry hh
  choose w hw hw' using fun i => lift_entry (hs i)
  have h₀ : inc ρ ∘ w=coords M (js T) := funext hw
  have h₁ : drop ρ ∘ w=coords M r := funext hw'
  have he : (leg v).Equation w := by
    rw [←Projective.map_equation _ (f:=inc ρ) (fun _ _ h => Subtype.ext h),leg_map _ _ hv,h₀]
    exact hx.1
  have hd := he.map (drop ρ)
  rwa [leg_map _ _ hv',h₁] at hd

theorem good_new {u : k} {r : Fin 2 → k}
    (hd : (E (ι ℚ m)).Δ≠0) (hr : ∀ i, Sp ρ (js T i) (r i))
    (hx : (leg (ι ℚ m)).Equation (coords M (js T)))
    (hu : (leg u).Nonsingular (coords M r)) : Regular M m T := by
  obtain ⟨i,hi⟩ := primitive hu
  refine smooth_proj hd hx ⟨i,fun h => hi ?_⟩
  have hs := coords_sp M hr i
  rw [h] at hs
  exact hs.unique (Sp.zero ρ)

variable {χ : Quad ℚ} {σ : inertiaOver χ ρ} (hq : 2<q) (hn : ¬q∣N)
  {γ : Γ ℚ} {f : Geom m →+ ReciprocalSums.EllipticCurves.Good.fiber m q k}

theorem frobenius_image (hd : (E (ι ℚ m)).Δ≠0) (hm : m.den<q)
    (hf : (E (muBar m q)).Δ≠0) (red : Reduction m q ρ γ f)
    (hs : JFrob T hq hn ρ)
    (hx : Regular M m T) (hu : Ready M ρ T)
    (he : ∀ l, (leg (ι ℚ m)).Equation (coords M (js (raised T hq hn l)))) :
    ∀ l, Regular M m (raised T hq hn l) ∧
      f (image M m (raised T hq hn l)) = ReciprocalSums.EllipticCurves.Inert.frob k (muBar m q) (f (image M m T)) := by
  obtain ⟨r,hr,hr'⟩ := hs
  let φ := _root_.frobenius k q
  have hb := good_old M (rat_place ρ hm) (good_fiber k hf) hr hx hu
  have hg := (red.carries (image M m T)).unique (full (coords_sp M hr) hx hb)
  obtain ⟨hb',hg'⟩ := project_map φ (from_base k (muBar m q)) hb
  rw [coords_map] at hb' hg'
  intro l
  have hs' : ∀ i, Sp ρ (js (raised T hq hn l) i) ((φ ∘ r) i) := hr' l
  have hy := good_new M hd hs' (he l) hb'
  refine ⟨hy,?_⟩
  rw [hg]
  exact ((red.carries (image M m (raised T hq hn l))).unique
    (full (coords_sp M hs') hy hb')).trans hg'

theorem transport {U : Tables ιc N} {g : GI}
    (hv : Regular M m T) (hg : g ∘ js T=js U) :
    act m g (image M m T)=image M m U := by
  have hx := (project_map g.toRingHom (g.commutes m) hv).2
  rw [coords_map,show g.toRingHom ∘ js T = js U from hg] at hx
  exact hx.symm

omit [CharP k q] in
/-- Actual addition in the target curve: the old relation needed for
a Hecke identity is now the geometric sum, not a Galois norm hypothesis. -/
theorem cyclic_sum (ho : JOrbit T hq hn σ)
    (hr : ∀ l, Regular M m (raised T hq hn l)) (l : Option (ZMod q)) :
    move m (σ.val^(q+1)) (image M m (raised T hq hn l))=image M m (raised T hq hn l) ∧
    orbitTrace σ.val (q+1) (image M m (raised T hq hn l))=
      ∑ t : Option (ZMod q), image M m (raised T hq hn t) := by
  obtain ⟨e,_,he,hc⟩ := ho l
  refine ⟨transport M (hr l) hc,?_⟩
  unfold orbitTrace
  rw [←Fin.sum_univ_eq_sum_range]
  exact (Finset.sum_congr rfl (fun i _ => transport M (hr l) (he i))).trans
    (e.sum_comp fun t => image M m (raised T hq hn t))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
end
