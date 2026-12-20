import ReciprocalSums.DescentCohomology.CTCharter
import ReciprocalSums.RayClassGroups.OldFrob
import ReciprocalSums.RayClassGroups.Bound

/-! On the actual Balanced prime selection every old tame coordinate
is a two-adic unit. The strengthened Charter keeps exactly that selection.
No conclusion about arbitrary bare Charter or Storm predicates is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField PowerSeries ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open scoped Classical Topology

variable {k d : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

section
variable {K : IntermediateField ℚ AA} [NumberField K]
  [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {r n p : ℕ} [Fact r.Prime]
  {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
  {f : 𝓞 K →+* ZMod r} {δ α x : 𝓞 K} {γ : GI}
  {φ : K.fixingSubgroup →* Digit n}

/-- The sign of the genuine old Frobenius fixes the linear coefficient. -/
theorem old_coord (he : Intertwines i ρ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hs : ScalarBound f (φ.comp ρ)) (hp : p ∈ S) (hpr : p.Prime) (ho : ¬p∣2)
    (g : K.fixingSubgroup) (hF : AbsoluteFrob p g.val) :
    ((φ g).toAdd.val : ZMod 2) = 1 := by
  letI : Fact p.Prime := ⟨hpr⟩
  obtain ⟨σ,hσ⟩ := he.bijective.2 g
  obtain ⟨κ,hκ,hlin⟩ := hs.2.2.2.2.1
  have h₀ : coeff 1 (ReciprocalSums.RayClassGroups.series (φ.comp ρ) σ) = 1 :=
    (hlin σ).trans (he.old_bit h.mod8 ho (h.symbols p hp) hκ (by rw [hσ]; exact hF))
  rwa [ReciprocalSums.RayClassGroups.series,twist_one,MonoidHom.comp_apply,hσ] at h₀

end

/-- Identical to the ultralimit defining the tame coordinate on an old tooth. -/
theorem lim_unit {V : Ultrafilter ℕ} {a : ℕ → ℕ}
    (h : ∀ᶠ j in V, (a j : ZMod 2) = 1) :
    IsUnit (V.map (fun j => (a j : ℤ_[2]))).lim := by
  let t : ℕ → ℤ_[2] := fun j => (a j : ℤ_[2])
  have ht : Tendsto t V (𝓝 (V.map t).lim) := (V.map t).le_nhds_lim
  apply PadicInt.isUnit_iff.mpr
  refine tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with j hj
  apply Eq.symm
  apply PadicInt.norm_natCast_eq_one_iff.mpr
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro hd
  exact one_ne_zero (hj.symm.trans ((ZMod.natCast_eq_zero_iff _ 2).mpr hd))

/-- Exactly the identification of the Signed ray and the tame address
supplied by Crew.together; no choice of a generator or a normalization. -/
def OldUnits (χ : Quad ℚ) (S : Finset ℕ) (l : ℕ → ℕ) : Prop :=
  ∀ (V : Ultrafilter ℕ), (V : Filter ℕ) ≤ atTop →
    ∀ η : ∀ j, cutGroup χ →* Digit (height (l j)),
    (∀ᶠ j in V, ∃ (a : (cutField χ).fixingSubgroup)
        (φ : (cutField χ).fixingSubgroup →* Digit (height (l j))),
      Signed (l j) a φ ∧ ∀ (t : (cutField χ).fixingSubgroup) (t' : cutGroup χ),
        t.val=t'.val → φ t=η j t') →
    ∀ p ∈ S, ∀ g : cutGroup χ, AbsoluteFrob p g.val →
      IsUnit (V.map (fun j => ((η j g).toAdd.val : ℤ_[2]))).lim

theorem Balanced.old_units [hd : Fact d.Prime] {hχ : Cuts (-(d:ℚ)) χ} {s : Sample k ε m}
    {H : (cutGroup χ →* ReciprocalSums.OnePlace.Dyadic) → (ℕ → ℕ) → (ℕ → cutGroup χ) → ℕ → Prop}
    (h : Balanced s hχ S H) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    Balanced s hχ S (fun ψ l v j => H ψ l v j ∧ OldUnits χ S l) := by
  let _ := cut_number_field hχ
  let _ := quadratic_order (cut_degree hχ)
  obtain ⟨hf,θ,u,ρ,δ,ω,α,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,rest⟩ := h
  refine ⟨hf,θ,u,ρ,δ,ω,α,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,?_⟩,rest⟩
  intro y hy
  refine ⟨hgauge y hy,?_⟩
  obtain ⟨_,A₀,u₀,hu₀,L₀,hnum,hfin,z,hcut,hz,hsize,tail⟩ := rest
  obtain ⟨F⟩ := hf
  obtain ⟨g₀,Q,e,hz',_,_,P,hP,_⟩ := tail F
  have hop : IsOpen ((cutField χ).fixingSubgroup : Set GI) := by
    rw [ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
    exact ReciprocalSums.EllipticCurves.Center.cut_open χ
  intro V hV η hη p hp t' ht'
  let t : (cutField χ).fixingSubgroup :=
    ⟨t'.val, by rw [ReciprocalSums.EllipticCurves.Center.cut_fixing χ]; exact t'.property⟩
  apply lim_unit
  filter_upwards [hη, hP.filter_mono hV,
    (hdeg.eventually (eventually_ge_atTop 3)).filter_mono hV] with j hj hj' hn'
  obtain ⟨a,φ,ha,hφ⟩ := hj
  obtain ⟨hfj,f,x,_,_,hprime,_⟩ := hj'.1
  letI := hfj
  have hsize' : 4 < 2^(height (l j)) :=
    lt_of_lt_of_le (by decide : 4<2^3) (Nat.pow_le_pow_right (by decide) hn')
  have hb := ha.scalar_bound hop hE hρ hd.out hm h7 hδ hw hprime hsize'
  rw [←hφ t t' rfl]
  exact old_coord hE hprime hb hp (hS p hp).1 (hS p hp).2 t ht'

theorem Balanced.charter_units [Fact d.Prime] {hχ : Cuts (-(d:ℚ)) χ} {s : Sample k ε m}
    {H : (cutGroup χ →* ReciprocalSums.OnePlace.Dyadic) → (ℕ → ℕ) → (ℕ → cutGroup χ) → ℕ → Prop}
    (h : Balanced s hχ S H) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    Charter s hχ S (fun ψ l v j => H ψ l v j ∧ OldUnits χ S l) :=
  (h.old_units hm h7 hS).charter

end ReciprocalSums.DescentCohomology.Stage
end
