import ReciprocalSums.ModularForms.CrossHBalance
import ReciprocalSums.Modularity.OldUnits

/-! A single balanced system, including its actual dyadic characters
and the signs at every odd old place. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Stage
open ReciprocalSums.DescentCohomology.Wires (Tag allowance)
open ReciprocalSums.DescentCohomology.Stage (product old_coord lim_unit OldUnits)
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.CrossPrime.Triad.Residual (StrictControl)
open ReciprocalSums.RayClassGroups PowerSeries Matrix
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup)
open ReciprocalSums.QuadraticOrders
open scoped Classical Topology PowerSeries.WithPiTopology

variable {d : ℕ} {α β : ℚ} {χ : Quad ℚ} {S : Finset ℕ} {V : Axes (Geom α β)}
variable {K : IntermediateField ℚ AA}
def Papers (α β:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (T:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (c r:ℕ)
    (φ:K.fixingSubgroup→*Digit (height r)):Prop:=
  (∃a:K.fixingSubgroup,ExactTame K.fixingSubgroup r a ∧ Signed r a φ) ∧
  Largest r φ ∧ Function.Surjective (fun g=>(T g,φ g)) ∧
  Towers K c α β r S ρ T φ ∧ StrictControl α β ρ r S (φ.comp ρ)

def Charter (s : RadicalFrame α β) (V : Axes (Geom α β)) [Fact d.Prime] (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ)
    (H:(cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)→(ℕ→ℕ)→(ℕ→cutGroup χ)→ℕ→Prop) : Prop :=
  let :=cut_number_field hχ
  let K:=cutField χ
  Nonempty (K →+* ℚ_[2]) ∧
  ∃ (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (u:AA ≃ₐ[K] Ω K)
    (ρ:Γ K→*K.fixingSubgroup) (p:ℕ→ℕ) (τ:K.fixingSubgroup)
    (v:ℕ→K.fixingSubgroup) (γ:ℕ→cutGroup χ),
    Visible K.fixingSubgroup S θ ∧ Visible (cutGroup χ) S ψ ∧
    (∀(t:K.fixingSubgroup) (t':cutGroup χ),t.val=t'.val→θ t=ψ t') ∧
    ReciprocalSums.RayClassGroups.Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    (∃δ ω:𝓞 K,δ^2= -(d:𝓞 K) ∧ 2*ω=1+δ) ∧
    Tendsto (fun j=>ReciprocalSums.RayClassGroups.height (p j)) atTop atTop ∧ Tendsto p atTop atTop ∧
    (∀n:ℕ,∀ᶠ j in atTop,p j ≡ 1 [MOD (2^n)]) ∧
    (∀j,(γ j).val=(v j).val) ∧
    (∀ᶠ j in atTop,(p j).Prime ∧ AbsoluteFrob (p j) (v j).val ∧ shave 3 (θ (v j))=Multiplicative.ofAdd 4) ∧
    Tendsto (fun j=>(γ j).val) atTop (𝓝 τ.val) ∧
    Tendsto (fun j=>action V (γ j).val) atTop (𝓝 (action V τ.val)) ∧
    (action V τ.val).det=1 ∧ (action V τ.val).trace≠2 ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧ Tendsto (fun j=>cutSize (p j)) atTop atTop ∧
  ∃ (L₀:IntermediateField ℚ AA) (_:NumberField L₀) (_:Fintype (OddPlaces L₀ (product S))),
    Cut ρ (bit ρ θ) L₀ ∧ H ψ p γ (Fintype.card (ReciprocalSums.DescentCohomology.Cycle.Axis L₀ (product S))) ∧
    ∀ F:K→+*ℚ_[2],Separated ρ F ∧
      ∀ᶠ j in atTop,∃(a:K.fixingSubgroup) (φ:K.fixingSubgroup→*Digit (ReciprocalSums.RayClassGroups.height (p j))),
        ExactTame K.fixingSubgroup (p j) a ∧ Signed (p j) a φ ∧
        Papers α β S ρ θ (18*Nat.card (Tag K (allowance d S))) (p j) φ

theorem Balanced.charter [Fact d.Prime] {hχ:Cuts (-(d:ℚ)) χ} {s:RadicalFrame α β}
    {H:(cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)→(ℕ→ℕ)→(ℕ→cutGroup χ)→ℕ→Prop}
    (h:Balanced s V hχ S H) : Charter s V hχ S H := by
  let _:=cut_number_field hχ
  let _:=quadratic_order (cut_degree hχ)
  obtain ⟨hf,θ,u,ρ,δ,ω,α₀,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,
    _,A₀,u₀,hu₀,L₀,hnum,hfin,z,hcut,_,⟨x,hx,hsize⟩,tail⟩:=h
  let _:=hnum
  let _:=hfin
  have eg:∀ᶠ i in atTop,(v' i).val=g i:=hv.mono fun i hi=>(hv' i).trans hi
  refine ⟨hf,θ,ψ,u,ρ,l,τ,v,v',hθ,hψ,hmatch,hE,hρ,hbij,⟨δ,ω,hδ,hw⟩,hdeg,hpr,hn,hv',
    ?_,hg.congr' (eg.mono fun _ hi=>hi.symm),hJ.congr' (eg.mono fun _ hi=>congrArg (action V) hi.symm),ht,htr,h4,hcs,
    L₀,hnum,hfin,hcut,?_,?_⟩
  · filter_upwards [hv,hnext] with j hj hj'
    exact ⟨(hl j).1,by rw [hj];exact (hl j).2.2,hj'⟩
  · rw [hsize]
    exact hgauge x hx
  intro F
  obtain ⟨g₀,Q,e,hz,_,_,P,hP,_⟩:=tail F
  refine ⟨hz,?_⟩
  filter_upwards [hP] with j hj
  obtain ⟨_,f,x,a,φ,_,ha,hφ,hL,hS,hC,hT,_⟩:=hj.1
  exact ⟨a,φ,ha,hφ,⟨a,ha,hφ⟩,hL,hS,hT,hC⟩

theorem Balanced.old_units [hd : Fact d.Prime] {hχ : Cuts (-(d:ℚ)) χ} {s : RadicalFrame α β}
    {H : (cutGroup χ →* ReciprocalSums.OnePlace.Dyadic) → (ℕ → ℕ) → (ℕ → cutGroup χ) → ℕ → Prop}
    (h : Balanced s V hχ S H) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    Balanced s V hχ S (fun ψ l v j => H ψ l v j ∧ OldUnits χ S l) := by
  let _ := cut_number_field hχ
  let _ := quadratic_order (cut_degree hχ)
  obtain ⟨hf,θ,u,ρ,δ,ω,α₀,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,rest⟩ := h
  refine ⟨hf,θ,u,ρ,δ,ω,α₀,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα₀,hN,hdeg,hpr,hn,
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
  have hsize' : 4 < 2^(ReciprocalSums.RayClassGroups.height (l j)) :=
    lt_of_lt_of_le (by decide : 4<2^3) (Nat.pow_le_pow_right (by decide) hn')
  have hb := ha.scalar_bound hop hE hρ hd.out hm h7 hδ hw hprime hsize'
  rw [←hφ t t' rfl]
  exact old_coord hE hprime hb hp (hS p hp).1 (hS p hp).2 t ht'

theorem Balanced.charter_units [Fact d.Prime] {hχ : Cuts (-(d:ℚ)) χ} {s : RadicalFrame α β}
    {H : (cutGroup χ →* ReciprocalSums.OnePlace.Dyadic) → (ℕ → ℕ) → (ℕ → cutGroup χ) → ℕ → Prop}
    (h : Balanced s V hχ S H) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    Charter s V hχ S (fun ψ l v j => H ψ l v j ∧ OldUnits χ S l) :=
  (h.old_units hm h7 hS).charter

end ReciprocalSums.CrossPrime.Triad.Stage
end
