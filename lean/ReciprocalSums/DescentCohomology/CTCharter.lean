import ReciprocalSums.DescentCohomology.CTFleet

/-! Extract a single physical family carrying its original arithmetic
and geometric names. In particular, the old mass here is the degree
of the actual quadratic cut, not a fresh bound on its dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Stage

open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Label ReciprocalSums.DescentCohomology.Decomposition ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.TameLift
open scoped Classical Topology PowerSeries.WithPiTopology

variable {k d N r : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}
variable {K L : IntermediateField ℚ AA} [NumberField L]
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}

open ReciprocalSums.DescentCohomology.Station
open ReciprocalSums.DescentCohomology.Spread (Channels)

def Papers (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (T:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (c r:ℕ)
    (φ:K.fixingSubgroup→*Digit (height r)):Prop:=
  (∃a:K.fixingSubgroup,ExactTame K.fixingSubgroup r a ∧ Signed r a φ) ∧
  Largest r φ ∧ Function.Surjective (fun g=>(T g,φ g)) ∧
  Towers K c m r S ρ T φ ∧ StrictControl m ρ r S (φ.comp ρ)

def Charter (s : Sample k ε m) [Fact d.Prime] (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ)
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
    Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    (∃δ ω:𝓞 K,δ^2= -(d:𝓞 K) ∧ 2*ω=1+δ) ∧
    Tendsto (fun j=>height (p j)) atTop atTop ∧ Tendsto p atTop atTop ∧
    (∀n:ℕ,∀ᶠ j in atTop,p j ≡ 1 [MOD (2^n)]) ∧
    (∀j,(γ j).val=(v j).val) ∧
    (∀ᶠ j in atTop,(p j).Prime ∧ AbsoluteFrob (p j) (v j).val ∧ shave 3 (θ (v j))=Multiplicative.ofAdd 4) ∧
    Tendsto (fun j=>(γ j).val) atTop (𝓝 τ.val) ∧
    Tendsto (fun j=>J_matrix s (γ j).val) atTop (𝓝 (J_matrix s τ.val)) ∧
    (J_matrix s τ.val).det=1 ∧ (J_matrix s τ.val).trace≠2 ∧
    shave 3 (θ τ)=Multiplicative.ofAdd 4 ∧ Tendsto (fun j=>cutSize (p j)) atTop atTop ∧
  ∃ (L₀:IntermediateField ℚ AA) (_:NumberField L₀) (_:Fintype (OddPlaces L₀ (product S))),
    Cut ρ (bit ρ θ) L₀ ∧ H ψ p γ (Fintype.card (Cycle.Axis L₀ (product S))) ∧
    ∀ F:K→+*ℚ_[2],Separated ρ F ∧
      ∀ᶠ j in atTop,∃(a:K.fixingSubgroup) (φ:K.fixingSubgroup→*Digit (height (p j))),
        ExactTame K.fixingSubgroup (p j) a ∧ Signed (p j) a φ ∧
        Papers m S ρ θ (18*Nat.card (Tag K (allowance d S))) (p j) φ

theorem Balanced.charter [Fact d.Prime] {hχ:Cuts (-(d:ℚ)) χ} {s:Sample k ε m}
    {H:(cutGroup χ→*ReciprocalSums.OnePlace.Dyadic)→(ℕ→ℕ)→(ℕ→cutGroup χ)→ℕ→Prop}
    (h:Balanced s hχ S H) : Charter s hχ S H := by
  let _:=cut_number_field hχ
  let _:=quadratic_order (cut_degree hχ)
  obtain ⟨hf,θ,u,ρ,δ,ω,α,l,g,τ,v,hθ,hE,hρ,hbij,hδ,hw,hα,hN,hdeg,hpr,hn,
    hl,hg,hJ,ht,htr,hv,hvθ,h4,hnext,hcs,⟨ψ,v',hψ,hv',hmatch,hgauge⟩,
    _,A₀,u₀,hu₀,L₀,hnum,hfin,z,hcut,_,⟨x,hx,hsize⟩,tail⟩:=h
  let _:=hnum
  let _:=hfin
  have eg:∀ᶠ i in atTop,(v' i).val=g i:=hv.mono fun i hi=>(hv' i).trans hi
  refine ⟨hf,θ,ψ,u,ρ,l,τ,v,v',hθ,hψ,hmatch,hE,hρ,hbij,⟨δ,ω,hδ,hw⟩,hdeg,hpr,hn,hv',
    ?_,hg.congr' (eg.mono fun _ hi=>hi.symm),hJ.congr' (eg.mono fun _ hi=>congrArg (J_matrix s) hi.symm),ht,htr,h4,hcs,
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

end ReciprocalSums.DescentCohomology.Stage
end


noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Velu CM.Return.Landing CM.QSeries CM.QSeries.Quay
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {k N p q T : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

open ReciprocalSums.OnePlace Filter

def License (s:Sample k ε m) (N:ℕ) [NeZero N] (δ:ℚ) (M:Model)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ ιc:AA→+*ℂ, ∃ B:ℕ, ∀ (T q:ℕ) [Fact q.Prime],B≤T → q≠2 → q.Coprime N →
  ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (_:CompanionData (T+q+4*N) m p χ)
    (hχ:Cuts (-(p:ℚ)) χ),
    let := cut_number_field hχ
    let := quadratic_order (cut_degree hχ)
    7<p ∧ AxisPair.Hilbert.ClearAt M N p ∧ ReciprocalSums.CMCharacters.Selected p (tame N) ∧ (∀ r∈tame N,r<p ∧ r∣p+1) ∧ CutMatrix s hχ (tame N) ∧
    StrictFamily m hχ (tame N) ∧
    ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ AxisPair.Ray.Realized χ m M X ιc ∧
      ReciprocalSums.DescentCohomology.Stage.Charter s hχ (tame N)
        (fun ψ l v j => AxisPair.Ray.Metered χ m δ ψ l v j X M ιc V c ∧
          AxisPair.Pulse.Port s δ ψ l v j X M ιc)

def Licensed (s:Sample k ε m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) : Prop :=
  ∃ (N:ℕ) (hN:1<N) (δ:ℚ) (M:Model),
    letI : NeZero N := ⟨(lt_trans Nat.zero_lt_one hN).ne'⟩
    4∣N ∧ supports m N ∧ δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match D M m δ N ∧
      Param M m hN 0 (periodMap D he) ((δ:ℂ)/D.r) ∧
        License s N δ M (periodMap D he) ((δ:ℂ)/D.r)

theorem EvenedFamily.license {s:Sample k ε m} {D:Mark L α β}
    {he:WP.lam L α β=(m:ℂ)} (h:EvenedFamily s D he) : Licensed s D he := by
  obtain ⟨d,hd,hn,hs,h⟩ := h
  obtain ⟨hN,δ,M,hd,hδ,hm,hparam,hh⟩ := h d hd (dvd_refl d)
  letI : NeZero (d^2) := ⟨(lt_trans Nat.zero_lt_one hN).ne'⟩
  have h4 : 4∣d^2 := pow_dvd_pow_of_dvd hn 2
  have support:supports m (d^2) := fun q hp hq =>
    (hs q hp hq).trans (dvd_pow_self d (by decide : 2≠0))
  obtain ⟨ιc,B,hB⟩ := hh.landed hN h4 support D he hd hδ hm
  obtain ⟨C,hC⟩ := AxisPair.Hilbert.clean_at_all M hN (hm.mono fun _ h=>h.1)
  refine ⟨d^2,hN,δ,M,h4,support,hd,hδ,hm,hparam,ιc,max B C,?_⟩
  intro T q hq hT hq' hcop
  obtain ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hC',hF,X,ha,hr,hR⟩ :=
    hB T q ((le_max_left _ _).trans hT) hq' hcop
  let _ := cut_number_field hχ
  let _ := quadratic_order (cut_degree hχ)
  have hlarge:C<p := by have := hP.1;omega
  exact ⟨p,hp,χ,hP,hχ,h7,hC p hlarge hp.out,hsel,hb,hC',hF,X,ha,hr,hR.charter⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
